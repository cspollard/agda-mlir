# Shared by the oracle comparisons (test/{linalg,grad,forward,random}.sh).
# awk's `abs(want - got) > tol` is false when either side is NaN, so
# non-finite values are compared as words: nan with nan, inf with inf of
# the same sign, and nothing else.  Anything that is not a number differs.
function abs(x) { return x < 0 ? -x : x }
function kind(s) {
  s = tolower(s)
  if (s ~ /^[-+]?nan/) return "nan"
  if (s ~ /^-inf/) return "-inf"
  if (s ~ /^[+]?inf/) return "inf"
  if (s ~ /^[-+]?[.]?[0-9]/) return "finite"
  return "junk"
}
function differ(want, got, tol,    w, g) {
  w = kind(want); g = kind(got)
  if (w != "finite" || g != "finite") return w != g || w == "junk"
  return !(abs(want - got) <= tol)
}
