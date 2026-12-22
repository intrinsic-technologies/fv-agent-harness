import Kernel.Proofs.LoaderBoundaryAvoid
import Kernel.Proofs.LoaderBoundaryTarget

namespace Kernel.Proofs.Direct.SlotModel.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule
open Direct.LoaderBoundary (Avoids)
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def Protected (p : Addr) : Prop := GuardBytes p ∨ BootPT.area p

theorem protectedStore {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1a00000) :
    Avoids Protected (Write.store a v).journal := by
  have guard := Avoids.aboveRoles (v := v) mac flag lo
  refine ⟨guard.1,?_⟩
  rintro p b mem (role|table)
  · exact guard.2 p b mem role
  · obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
    unfold BootPT.area at table
    rw [addr_sum _ _ (by omega)] at table
    omega

theorem protectedSavedRsp (v : Addr) : Avoids Protected (Write.store 0x62a980 v).journal :=
  protectedStore (by decide) (by decide) (by decide) (by decide)

theorem protectedFrameWord {k : Nat} (i : Fin 16) (hk : k < 22) (v : Addr) :
    Avoids Protected (Write.store (cell (procTF i) k) v).journal := by
  have base := procTF_nat i
  have low : (cell (procTF i) k).toNat = (procTF i).toNat + 8*k :=
    addr_sum _ _ (by omega)
  refine .store (logFrameWord i hk v) ?_ (by omega)
  rintro p hp (g|t)
  · apply (g.outside i).1
    unfold Window at hp ⊢
    omega
  · unfold BootPT.area at t
    unfold Window at hp
    omega

macro "slot_protected_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (slot_avoid_step $site with [$facts,*]
   all_goals try exact protectedStore (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

end Kernel.Proofs.Direct.SlotModel.LoaderBoundary
