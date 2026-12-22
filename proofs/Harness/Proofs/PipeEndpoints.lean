import Harness.Proofs.PipeReleaseAtReturn
import X86Proofs.Refine.Lemma.Store
import Harness.Spec.Agent.Pipes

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
open _root_.JobChannel.Harness.Isolation Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.PacketFilter
variable {wr : Bool}

structure Routed (m : Ram) (d : Pipe) (wr : Bool) : Prop where
  number : (ramReadU32 m (descriptorAt d wr)).toNat % 65536 = (object d wr).val + 1
  kind : (ramReadU32 m (openAt d wr+4)).toNat = if wr then 4 else 3
  channel : (ramReadU32 m (openAt d wr+8)).toNat = (index d).val

theorem descriptor_bound (d : Pipe) (wr : Bool) :
    4096 ≤ (descriptorAt d wr).toNat ∧ (descriptorAt d wr).toNat + 4 ≤ 0x220000 := by
  cases d <;> cases wr <;> decide

theorem open_bound (d : Pipe) (wr : Bool) :
    4096 ≤ (openAt d wr+4).toNat ∧ (openAt d wr+4).toNat + 4 ≤ 0x220000 ∧
    4096 ≤ (openAt d wr+8).toNat ∧ (openAt d wr+8).toNat + 4 ≤ 0x220000 := by
  cases d <;> cases wr <;> decide

theorem Routed.move (h : Routed m d wr) (same : ∀ y : Word, y.toNat < 0x220000 → m'[y]? = m[y]?) :
    Routed m' d wr := by
  have eq (x : Word) (low : x.toNat+4 ≤ 0x220000) : ramReadU32 m' x = ramReadU32 m x := by
    apply word_congr
    intro i hi
    exact congrArg (fun o : Option UInt8 => o.getD 0)
      (same _ (by rw [small_add (by omega)]; omega))
  obtain ⟨_,a,_,b⟩ := open_bound d wr
  constructor
  · rw [eq _ (descriptor_bound d wr).2]; exact h.number
  · rw [eq _ a]; exact h.kind
  · rw [eq _ b]; exact h.channel

theorem load16 (m : Ram) (a : Word) : memLoad m a 16 = (memLoad m a 32).setWidth 16 := by
  have h := X86Proofs.Refine.extractLsb'_memLoad m a (n := 32) 0 16 (by decide) (by decide) (by decide)
  rw [show a + BitVec.ofNat 64 (0 / 8) = a from BitVec.add_zero _] at h
  rw [← h]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat]

theorem Routed.half (h : Routed m d wr) :
    (memLoad m (descriptorAt d wr) 16).setWidth 64 = ordinal d wr := by
  apply BitVec.eq_of_toNat_eq
  rw [load16,BitVec.toNat_setWidth,BitVec.toNat_setWidth,←bits]
  exact congrArg (· % 2^64) h.number

end JobChannel.HTTPS.Agent.Pipes
