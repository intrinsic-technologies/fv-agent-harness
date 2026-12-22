import Harness.Proofs.PipeJournalWords

noncomputable section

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

theorem baseVal (d : Pipe) : (base d).toNat = 0x212960 + (index d).val * 4120 := by
  have ok := (index d).isLt
  unfold base ring
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem baseLow (d : Pipe) : (base d).toNat + 4120 ≤ 0x220000 := by
  have ok := (index d).isLt
  rw [baseVal]
  omega

theorem ordered (ne : d ≠ e) :
    (base d).toNat + 4120 ≤ (base e).toNat ∨
      (base e).toNat + 4120 ≤ (base d).toNat := by
  have diff : (index d).val ≠ (index e).val := by
    cases d <;> cases e <;> first | exact absurd rfl ne | decide
  rw [baseVal,baseVal]
  omega

theorem countVal (d : Pipe) : (base d + 16).toNat = (base d).toNat + 16 := by
  have bd := baseLow d
  exact small_add (i := 16) (by omega)

theorem headVal (d : Pipe) : (base d + 12).toNat = (base d).toNat + 12 := by
  have bd := baseLow d
  exact small_add (i := 12) (by omega)

theorem cellVal (d : Pipe) (hi : i < chunkMax) :
    (cell d i).toNat = (base d).toNat + (24+i) := by
  have bd := baseLow d
  unfold chunkMax at hi
  exact small_add (by omega)

theorem After.away (h : After r k p v) (lo : x.toNat < 0x1600000)
    (top : p.toNat + n/8 ≤ 0x1600000)
    (apart : x.toNat < p.toNat ∨ p.toNat + n/8 ≤ x.toNat) :
    ramReadByte (r.state (k+1)).cpu.external x = ramReadByte (r.state k).cpu.external x := by
  rw [Below.byte h lo]
  apply congrArg (fun o : Option UInt8 => o.getD 0)
  refine memStore_getElem?_of_ne _ _ _ _ ?_
  intro t ht eq
  have addr := small_add (a := p) (i := t) (by omega)
  rw [eq] at addr
  omega

theorem After.wordApart (h : After r k p v) (lo : x.toNat + 4 ≤ 0x1600000)
    (top : p.toNat + n/8 ≤ 0x1600000)
    (apart : x.toNat + 4 ≤ p.toNat ∨ p.toNat + n/8 ≤ x.toNat) :
    ramReadU32 (r.state (k+1)).cpu.external x = ramReadU32 (r.state k).cpu.external x := by
  apply word_congr
  intro i hi
  have eq := small_add (a := x) (i := i) (by omega)
  apply h.away _ top <;> omega

def sampleAt (r : KernelRun) (k : Nat) (d : Pipe) := sample (r.state k).cpu.external d

structure Stationary (r : KernelRun) (k : Nat) (d : Pipe) : Prop where
  live : (sampleAt r (k+1) d).allocated = (sampleAt r k d).allocated
  used : (sampleAt r (k+1) d).buffer.used = (sampleAt r k d).buffer.used
  cells : ∀ i < chunkMax, (sampleAt r (k+1) d).buffer.atIndex i =
    (sampleAt r k d).buffer.atIndex i

theorem After.apart (h : After r k p v)
    (top : p.toNat + n/8 ≤ 0x1600000)
    (side : p.toNat + n/8 ≤ (base d).toNat ∨ (base d).toNat + 4120 ≤ p.toNat) :
    Stationary r k d := by
  have bd := baseLow d
  have count := countVal d
  constructor
  · exact congrArg (fun w : UInt32 => w == 1)
      (h.wordApart (x := base d) (by omega) top (by omega))
  · exact congrArg UInt32.toNat
      (h.wordApart (x := base d+16) (by omega) top (by omega))
  · intro i hi
    have addr := cellVal d hi
    unfold chunkMax at hi
    exact h.away (x := cell d i) (by omega) top (by omega)

theorem After.other (h : After r k p v) (ne : d ≠ e)
    (inside : (base d).toNat ≤ p.toNat ∧ p.toNat+n/8 ≤ (base d).toNat+4120) :
    Stationary r k e := by
  have bd := baseLow d
  have side := ordered ne
  exact h.apart (by omega) (by omega)

end JobChannel.HTTPS.Agent.Pipes
