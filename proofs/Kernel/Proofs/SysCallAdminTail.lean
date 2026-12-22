import Kernel.Proofs.SysCallAdminPlan
import Kernel.Proofs.NicAdminSubmitTail
import Kernel.Proofs.NetRunTxCursorSites

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

slot_rule NicAdmin.Submit.ip209dfd
slot_rule NicAdmin.Submit.ip209e03
slot_rule NicAdmin.Submit.ip209e0f
slot_rule EntryRestore.Nic.ip209e0c

end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther followOther)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {K : Addr → Prop} {x : View} {h : Nat} {q : Addr}

theorem ip209e05 : Site 0x209e05 (RoleLoader.store16 0 (.rip 0x420bd4)) :=
  ⟨RoleLoader.store16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    RoleLoader.store16_local _ _,by decide +kernel,by intro s t; rfl⟩

def TailP (q : Addr) : Prop := Widen AdminP q ∧ ¬ Window 0x62a9e0 2 q

theorem TailP.input (hp : TailP q) : Inputs q := AdminP.input hp.1
theorem TailP.away (hp : TailP q) : ¬ Window 0x62a9e0 2 q := hp.2

theorem avoidTail (hK : ∀ q, K q → ¬ Window 0x62a9e0 2 q) (v : BitVec 16) :
    Avoids K (Write.store 0x62a9e0#64 v).journal := by
  refine .store (.store ?_ ?_) ?_ (by decide)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · intro p hp k
    exact hK p k (by unfold Window at hp ⊢; simp at hp; omega)

theorem loadAddr : (0x209dfd : Addr) + 6 + (0x420bdd#32).signExtend 64 = 0x62a9e0 := by
  decide +kernel
theorem storeAddr : (0x209e05 : Addr) + 7 + (0x420bd4#32).signExtend 64 = 0x62a9e0 := by
  decide +kernel

theorem addTailA (pc : x.pc = 0x209dfd) (tail : memLoad x.ram 0x62a9e0 16 = BitVec.ofNat 16 h) :
    OtherCert K 2 x (fun y => y.pc = 0x209e05 ∧ y.regs[0].setWidth 16 = BitVec.ofNat 16 (h+1) ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  refine AvoidCert.issue (markOther _ _ NicAdmin.Submit.ip209dfd rfl unchanged rfl) pc ?_
    (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.pc + 6 + (0x420bdd#32).signExtend 64) 4
    rw [pc,loadAddr]
    exact ⟨by decide,by decide,fun p l u => Workspace.input (.inl ⟨by simp at l; omega,
      by simp at u; omega⟩)⟩
  · change AvoidCert K _ 1 ⟨x.pc+6,x.put 0 ((memLoad x.ram
      (x.pc+6+(0x420bdd#32).signExtend 64) 32).setWidth 64),x.flags,x.ram⟩ _
    rw [pc,loadAddr]
    slot_avoid_step (markOther _ _ NicAdmin.Submit.ip209e03 rfl unchanged rfl) with []
    refine .done ⟨rfl,?_,?_,rfl⟩
    · simpa using Direct.NicAdmin.Submit.incLow tail
    · intro j hj keep
      simp at keep
      simp [Ne.symm keep]

theorem saveTailA (hK : ∀ q, K q → ¬ Window 0x62a9e0 2 q) (pc : x.pc = 0x209e05)
    (ax : x.regs[0].setWidth 16 = BitVec.ofNat 16 (h+1)) :
    OtherCert K 1 x (fun y => y.pc = 0x209e0c ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram 0x62a9e0 (BitVec.ofNat 16 (h+1))) := by
  refine AvoidCert.issue (markOther _ _ ip209e05 rfl unchanged rfl) pc ?_
    (fun _ => ?_) fun _ => ?_
  · change Inside Workspace (x.pc+7+(0x420bd4#32).signExtend 64) 2
    rw [pc,storeAddr]
    exact ⟨by decide,by decide,fun p l u => .inl ⟨by simp at l; omega,by simp at u; omega⟩⟩
  · change Avoids K (Write.store (x.pc+7+(0x420bd4#32).signExtend 64)
      (x.regs[0].setWidth 16)).journal
    rw [pc,storeAddr]
    exact avoidTail hK _
  · change AvoidCert K _ 0 ⟨x.pc+7,x.regs,x.flags,memStore x.ram
      (x.pc+7+(0x420bd4#32).signExtend 64) (x.regs[0].setWidth 16)⟩ _
    rw [pc,storeAddr,ax]
    exact .done ⟨(show (0x209e05 : Addr) + 7 = 0x209e0c by decide),rfl,rfl⟩

theorem tailRegsA (pc : x.pc = 0x209e0c) (hh : h < 13)
    (ax : x.regs[0].setWidth 16 = BitVec.ofNat 16 (h+1)) :
    OtherCert K 2 x (fun y => y.pc = 0x209e14 ∧ y.regs[0] = bump (h+1) ∧
      y.regs[1] = 0xa800002c ∧ KeepsRegs [0,1] x.regs y.regs ∧ y.ram = x.ram) := by
  have value : (BitVec.ofNat 16 (h+1)).setWidth 64 = bump (h+1) :=
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ EntryRestore.Nic.ip209e0c rfl unchanged rfl) with
    [ProcRecovery.movzx16,ax]
  slot_avoid_step (markOther _ _ NicAdmin.Submit.ip209e0f rfl unchanged rfl) with []
  refine .done ⟨rfl,?_,by simp,?_,rfl⟩
  · simpa using value
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

theorem tailA (hK : ∀ q, K q → ¬ Window 0x62a9e0 2 q) (pc : x.pc = 0x209dfd) (hh : h < 13)
    (tail : memLoad x.ram 0x62a9e0 16 = BitVec.ofNat 16 h) :
    OtherCert K 5 x (Direct.NicAdmin.Submit.Tail h x) := by
  refine (addTailA pc tail).bind (k := 3) fun y ⟨yp,ax,keep,ram⟩ => ?_
  refine (saveTailA hK yp ax).bind (k := 2) fun z ⟨zp,regs,mem⟩ => ?_
  refine (tailRegsA zp hh (by rw [regs,ax])).weaken fun u ⟨up,val,db,stay,last⟩ => ?_
  rw [regs] at stay
  exact ⟨up,val,db,(keep.mono (by simp)).trans stay,by rw [last,mem,ram]⟩

variable [Kernel.Proofs.NetworkConfig]

theorem tailPlan (handler : KernelHandler w e sig) (ready : HighCert.Ready w e b)
    (state : KernelState b) (pc : (view b).pc = 0x209dfd) (hh : h < 13)
    (tail : memLoad (view b).ram 0x62a9e0 16 = BitVec.ofNat 16 h) :
    Resume.PlanCost e sig (Kernel.Proofs.Registry.PC.Avoid.OtherStep TailP w e sig) 5 k b
      (fun _ c => HighCert.Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
        ∃ y, Direct.NicAdmin.Submit.Tail h (view b) y ∧ Matches y (view c)) := by
  refine (followOther (i := k) (sig := sig) (fun _ hp => TailP.input hp) handler ready.toReady
    state (tailA (fun _ hp => TailP.away hp) pc hh tail) (.refl _)).history.weaken ?_
  rintro j c ⟨path,_,rd,kc,kp,dk,_,y,hy,mt⟩
  exact ⟨TxComplete.readyAfter ready rd kp (path.map fun _ _ _ _ _ s => s.1.1.kernel),kc,kp,dk,
    y,hy,mt⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
