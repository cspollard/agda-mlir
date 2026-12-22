# The pinned toolchain of agda-mlir: Agda 2.7.0.1, stdlib 2.3,
# agda-categories, LLVM/MLIR 23.  The agda-reals submodule must be
# checked out (git submodule update --init).
#
#   docker build -t agda-mlir .
#   docker run --rm agda-mlir make test-grad
#
# Building compiles Agda itself, which takes a while the first time.
FROM ubuntu:24.04

ENV LANG=C.UTF-8 LC_ALL=C.UTF-8
RUN apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates curl git make gcc libc6-dev ghc cabal-install \
      zlib1g-dev python3 python3-numpy
RUN curl -fsSL https://apt.llvm.org/llvm-snapshot.gpg.key \
      -o /usr/share/keyrings/llvm.asc \
 && echo "deb [signed-by=/usr/share/keyrings/llvm.asc] http://apt.llvm.org/noble/ llvm-toolchain-noble-23 main" \
      > /etc/apt/sources.list.d/llvm.list \
 && apt-get update \
 && apt-get install -y --no-install-recommends clang-23 llvm-23 mlir-23-tools \
 && for t in mlir-opt mlir-translate opt llc clang; do test -x /usr/lib/llvm-23/bin/$t || exit 1; done

RUN cabal update \
 && cabal install Agda-2.7.0.1 --index-state=2026-12-01T00:00:00Z --install-method=copy --installdir=/usr/local/bin

# The libraries, at the versions of .github/workflows/check.yml.
RUN git clone --depth 1 --branch v2.3 https://github.com/agda/agda-stdlib.git /opt/agda-stdlib \
 && git clone https://github.com/agda/agda-categories.git /opt/agda-categories \
 && git -C /opt/agda-categories checkout c2e7c13edfeb3536244777f760265f4cfe960960 \
 && sed -i 's/^depend: standard-library.*/depend: standard-library-2.3/' /opt/agda-categories/agda-categories.agda-lib \
 && mkdir -p /root/.agda \
 && printf '%s\n' /opt/agda-stdlib/standard-library.agda-lib /opt/agda-categories/agda-categories.agda-lib \
      > /root/.agda/libraries

# The Makefile reads LLVM_BIN; the libraries file is kept outside build/.
ENV LLVM_BIN=/usr/lib/llvm-23/bin MAKEFLAGS=LIBS=/root/agda-mlir-libraries

WORKDIR /work
COPY . .
# Build the generator, so that every `make test-*` starts from it.
RUN make build/agda-mlir-gen
