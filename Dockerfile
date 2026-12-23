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

# Ubuntu's cabal-install (3.8) predates Hackage's 2026 root key rotation, so
# give it the root keys of version 8 of https://hackage.haskell.org/root.json.
RUN mkdir -p /root/.cabal \
 && printf '%s\n' \
      'repository hackage.haskell.org' \
      '  url: http://hackage.haskell.org/' \
      '  secure: True' \
      '  root-keys:' \
      '    fe331502606802feac15e514d9b9ea83fee8b6ffef71335479a2e68d84adc6b0' \
      '    1ea9ba32c526d1cc91ab5e5bd364ec5e9e8cb67179a471872f6e26f0ae773d42' \
      '    0a5c7ea47cd1b15f01f5f51a33adda7e655bc0f0b0615baa8e271f4c3351e21d' \
      '    51f0161b906011b52c6613376b1ae937670da69322113a246a09f807c62f6921' \
      '    c7de58fc6a224b92b5b513f26fbb8b370f2d97c7cfe0075a951314a55734be93' \
      '    d26e46f3b631aae1433b89379a6c68bd417eb5d1c408f0643dcc07757fece522' \
      '  key-threshold: 3' \
      > /root/.cabal/config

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
