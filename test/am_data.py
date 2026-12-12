# Input for Testing.Argmax: a 5x4 matrix whose rows have a unique max,
# a tie (the first wins: NumPy's argmax gives 1), negatives only, all
# equal (0), and a max in the last column.  Expected: 2,1,3,0,3.
import sys
rows = ["1,0,5,2", "0,7,7,-1", "-4,-3,-9,-2.5", "3,3,3,3", "0.25,0.5,0.75,1"]
open(f"{sys.argv[1]}/z.csv", "w").write("\n".join(rows) + "\n")
