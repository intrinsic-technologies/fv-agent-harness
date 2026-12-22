import Kernel.Proofs.FamilyWait4State

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.FamilyWait4 (Stack pushRam freeRam Below FreeWin)
open Kernel.Proofs.Direct.SlotModel.Schedule (stateWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {a c : PlatformState} {y z : View}
  {S : Addr} {i : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
theorem stable_low (hw : valid w) {p : Addr}
    (lo : p.toNat < 0x1600000 ∨ (0x1a00000 ≤ p.toNat ∧ p.toNat < 0xa8000000))
    (nmi : ¬ (0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000)) : Resume.StableByte w p := by
  refine ⟨nmi,fun h => ?_⟩
  have := RunSecurity.nic_bound hw (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid h)
  omega

def Kept0 (S : Addr) (m : Ram) (p : Addr) : Prop :=
  (p.toNat < 0x1600000 ∨ (0x1a00000 ≤ p.toNat ∧ p.toNat < 0xa8000000)) ∧
  ¬ (0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000) ∧ ¬ Below S p ∧
  ∀ k : Fin 16, stateWord m k = 3 → ¬ FreeWin k.val p

omit [Kernel.Proofs.NetworkConfig] in
theorem kept0_payload (hw : valid w) {m : Ram} {p : Addr} (hp : Kept0 S m p) :
    ¬ w.inPayload 3 p := fun key => by
  rw [payload_iff hw] at key
  rcases hp.1 with h | h <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem kept0_slot {m : Ram} {p : Addr} (hp : Kept0 S m p) :
    ¬ (c6iMetalLayout.slotRange i).contains p := fun hit => by
  have := UserCopy.Bulk.slot_high hit
  rcases hp.1 with h | h <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem waitActual (hw : valid w) (stack : Stack S)
    (done : WaitDone S (Direct.HighCert.mask w (view a)) i z) (sh : Direct.HighCert.Shadow w z y)
    (stable : Frame (Resume.StableByte w) y.ram c.cpu.external) :
    Frame (Kept0 S a.cpu.external) a.cpu.external c.cpu.external := by
  have entry : Frame (fun p => ¬ w.inPayload 3 p) (Direct.HighCert.mask w (view a)).ram
      a.cpu.external := (Direct.HighCert.Shadow.masked w (view a)).mem
  have body : Frame (Kept0 S a.cpu.external) (Direct.HighCert.mask w (view a)).ram z.ram := by
    rcases done with ⟨_,r⟩ | ⟨k,m,hk,z3,r,fm,_⟩ | ⟨m,r,fm⟩
    · rw [r.ram]
      exact (Direct.FamilyWait4.push_frame stack _).mono fun _ h => h.2.2.1
    · rw [r.ram]
      have zk : stateWord a.cpu.external ⟨k,hk⟩ = 3 := by
        have z3' : memLoad (Direct.HighCert.mask w (view a)).ram
            (Direct.ProcessRun.fieldAddr ⟨k,hk⟩ 688) 32 = 3 := by
          rw [← slot_field hk]; exact z3
        exact ((entryInputs (a := a) hw).load (waitStateInside ⟨k,hk⟩)).trans z3'
      exact (fm.mono fun _ h => ⟨h.2.2.1,kept0_slot h⟩).trans
        ((Direct.FamilyWait4.free_frame hk m).mono fun _ h => h.2.2.2 ⟨k,hk⟩ zk)
    · rw [r.ram]
      exact fm.mono fun _ h => h.2.2.1
  intro p hp
  have np := kept0_payload hw hp
  exact (stable p (stable_low hw hp.1 hp.2.1)).trans
    ((sh.mem p np).trans ((body p hp).trans (entry p np).symm))

end Kernel.Proofs.Direct.SlotModel.SysTransition
