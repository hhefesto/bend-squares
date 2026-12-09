# bend-squares on the Bend hub: the package's entry. It imports every
# module, so the package holds them all: the library (bend-squares/Order,
# Square, Functor, Back, Galois, Adj, Equiv, Free; from 1.1.0.0 the
# relational layer Rel, RSquare, RAdj, Fuel, RNat) and its examples with
# their laws and proofs (bend-squares/examples/cata, cata/rec, ana,
# bendbis, stack), each at the path it has in the repository. 1.0.0.0 is
# published; 1.1.0.0 (this file) is not.
#
# A pair of languages imports the modules it uses, e.g.
#
#   import hhefesto-squares@1.0.0.0/bend-squares/Order.bend as O
#   import hhefesto-squares@1.0.0.0/bend-squares/Square.bend as Q
#   import hhefesto-squares@1.0.0.0/bend-squares/Equiv.bend as E
#
# (the source: https://github.com/hhefesto/bend-squares). README.md says what each
# module means and how to instantiate it. Bend 2.0.39.

import Base
import ./bend-squares/Order.bend as O
import ./bend-squares/Square.bend as Q
import ./bend-squares/Functor.bend as N
import ./bend-squares/Back.bend as B
import ./bend-squares/Galois.bend as K
import ./bend-squares/Adj.bend as A
import ./bend-squares/Equiv.bend as E
import ./bend-squares/Free.bend as R
import ./bend-squares/Rel.bend as Rl
import ./bend-squares/RSquare.bend as RQ
import ./bend-squares/RAdj.bend as RA
import ./bend-squares/Fuel.bend as Fu
import ./bend-squares/RNat.bend as RN
import ./bend-squares/examples/cata/PROOF.bend as Cata
import ./bend-squares/examples/ana/PROOF.bend as Ana
import ./bend-squares/examples/bendbis/PROOF.bend as Bendbis
import ./bend-squares/examples/stack/PROOF.bend as Stack
import ./bend-squares/examples/cata/rec/PROOF.bend as CataRec

# The package's version.
def version() -> String:
  "1.1.0.0"
