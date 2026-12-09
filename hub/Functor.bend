# bend-functor on the Bend hub: the package's entry. It imports every
# module, so the package holds them all: the library (bend-functor/Order,
# Square, Functor, Back, Galois, Adj, Equiv, Free) and its four examples
# with their laws and proofs (bend-functor/examples/cata, ana, bendbis,
# stack), each at the path it has in the repository.
#
# A pair of languages imports the modules it uses, e.g.
#
#   import hhefesto-functor@1.0.0/bend-functor/Order.bend as O
#   import hhefesto-functor@1.0.0/bend-functor/Square.bend as Q
#   import hhefesto-functor@1.0.0/bend-functor/Equiv.bend as E
#
# (the name is a proposal; nothing is published). README.md says what each
# module means and how to instantiate it. Bend 2.0.39.

import Base
import ./bend-functor/Order.bend as O
import ./bend-functor/Square.bend as Q
import ./bend-functor/Functor.bend as N
import ./bend-functor/Back.bend as B
import ./bend-functor/Galois.bend as K
import ./bend-functor/Adj.bend as A
import ./bend-functor/Equiv.bend as E
import ./bend-functor/Free.bend as R
import ./bend-functor/examples/cata/PROOF.bend as Cata
import ./bend-functor/examples/ana/PROOF.bend as Ana
import ./bend-functor/examples/bendbis/PROOF.bend as Bendbis
import ./bend-functor/examples/stack/PROOF.bend as Stack

# The package's version.
def version() -> String:
  "1.0.0"
