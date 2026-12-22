import Harness.Proofs.CallSites
import Harness.Proofs.ReadJoin
import Harness.Proofs.Transfer.Memory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Pipes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout X86Proofs
open _root_.JobChannel.Harness Harness.Spec.Runtime
open Low (Word)
variable {d e : Pipe} {j : Journal} {r : KernelRun} {k n i t : Nat} {m m' : Ram}
  {p a x : Word} {v : BitVec n}
open Low (stage Reached reg lo num stride Ordinary)
variable {root q : Word} {l u : Nat} {b : UInt8} {data : Bytes}
variable {len : Nat}
open Low (High Cell callee Called AtCall readTarget writeTarget)
variable {proc src dst ret sp high : Word}

def HoldsBytes (m : Ram) (p : Word) (data : Bytes) :=
  ∀ i (lt : i < data.length), 2^32 ≤ (p + num i).toNat ∧ m[p + num i]? = some data[i]

theorem HoldsBytes.move (h : HoldsBytes m p data) (eq : High m' m) :
    HoldsBytes m' p data := by
  intro i lt
  obtain ⟨hi,b⟩ := h i lt
  exact ⟨hi,(eq _ (.inr hi)).trans b⟩

theorem HoldsBytes.resident (h : HoldsBytes m p data) :
    JobChannel.CoreTransfer.Resident m p data := fun i lt => (h i lt).2

theorem HoldsBytes.unique {ys : Bytes} (h : HoldsBytes m p data) (h' : HoldsBytes m p ys)
    (size : data.length = ys.length) : data = ys := by
  apply List.ext_getElem size
  intro i hi hi'
  exact Option.some.inj ((h i hi).2.symm.trans (h' i hi').2)

def Above (m' m : Ram) (sp : Word) :=
  ∀ x : Word, sp.toNat ≤ x.toNat → x.toNat < 0x1600000 → m'[x]? = m[x]?

theorem Above.trans {m'' : Ram} (h : Above m' m sp) (j : Above m'' m' sp) :
    Above m'' m sp := fun a lo hi => (j a lo hi).trans (h a lo hi)

theorem Above.plain (h : Below m' m) : Above m' m sp := fun a _ hi => h a hi

theorem Shelter.above (h : Shelter r k t) (lo : 0x1200000 ≤ sp.toNat) :
    Above (r.state t).cpu.external (r.state k).cpu.external sp :=
  fun a bound hi => h.stack a (Nat.le_trans lo bound) hi

theorem Shelter.cell (h : Shelter r k t) (c : Cell (r.state k).cpu.external x) :
    Cell (r.state t).cpu.external x := by
  have lo := c.lo
  have hi := c.hi
  refine ⟨lo,hi,?_⟩
  intro j lt
  rw [h.stack _ (by rw [small_add (by omega)]; omega) (by rw [small_add (by omega)]; omega)]
  exact c.live j lt

theorem Static.block (eq : Static (r.state t).cpu.external (r.state k).cpu.external)
    (cap : len ≤ chunkMax) : block r t len = block r k len := by
  unfold Pipes.block
  congr 1
  funext j
  have lt := Nat.lt_of_lt_of_le j.isLt cap
  have e := scratchVal lt
  unfold chunkMax at lt
  exact eq.byte (by omega)

structure Back (r : KernelRun) (k l : Nat) (root ret sp : Word) : Prop where
  dest : Reached r l root ret
  ptr : reg (stage r l) 4 = sp+8
  keep : ∀ j, callee j → j ≠ 4 → reg (stage r l) j = reg (stage r k) j
  stack : Above (r.state l).cpu.external (r.state k).cpu.external (sp+8)

structure ToReturn (r : KernelRun) (k l : Nat) (root sp high : Word) (len : Nat) : Prop
    extends Back r k l root 0x202643 sp where
  over : Over r k l
  done : reg (stage r l) 0 = 0 → HoldsBytes (r.state l).cpu.external high (block r k len)

structure FromReturn (r : KernelRun) (k l : Nat) (root sp high : Word) (len : Nat) : Prop
    extends Back r k l root 0x202863 sp where
  order : k ≤ l
  stable : ∀ i, k ≤ i → i < l → Stays r i
  quiet : ∀ i, k ≤ i → i < l → Low.NoIssue r i
  present : ∀ x : Word, x.toNat < 0x1200000 →
    ((r.state k).cpu.external[x]?).isSome → ((r.state l).cpu.external[x]?).isSome
  same : High (r.state l).cpu.external (r.state k).cpu.external
  done : reg (stage r l) 0 = 0 → HoldsBytes (r.state k).cpu.external high (block r l len)

end JobChannel.HTTPS.Agent.Pipes
