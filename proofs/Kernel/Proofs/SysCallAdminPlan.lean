import Kernel.Proofs.SysCallAdminOpen
import Kernel.Proofs.SysCallTxCompleteLeaf
import Kernel.Proofs.NetRunDestroyCall
import Kernel.Proofs.SysCallTxCompleteReady

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen PassiveBytes)
open Kernel.Proofs.Registry.PC.Avoid (followOther)
open Kernel.Proofs.Direct.NicAdmin.Submit (Start)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {h : Nat} {q : Addr}

def AdminP (q : Addr) : Prop :=
  Kernel.Proofs.Registry.roleBytes q ∨ (Inputs q ∧ ¬ Area q)

theorem AdminP.input (h : Widen AdminP q) : Inputs q := by
  refine Kernel.Proofs.Direct.NetRun.DenialVisit.Widen.input (fun _ hp => ?_) q h
  rcases hp with role | ⟨inp,_⟩
  · exact Kernel.Proofs.Registry.PC.Journal.kept_input (.inl role)
  · exact inp

theorem AdminP.area (h : Widen AdminP q) : ¬ Area q := by
  rcases h with (role | ⟨_,away⟩) | passive
  · have := Kernel.Proofs.Registry.role_below role
    unfold Area Window
    omega
  · exact away
  · have := passive.bounds
    unfold Area Window
    omega

variable [Kernel.Proofs.NetworkConfig]

theorem openPlan (handler : KernelHandler w e sig) (ready : HighCert.Ready w e b)
    (state : KernelState b) (pc : (view b).pc = 0x209d70) (sp : (view b).regs[4] = 0x123fe48)
    (di : (view b).regs[7] = 0x123fe90)
    (tail : memLoad (view b).ram 0x62a9e0 16 = BitVec.ofNat 16 h) (hh : h < 13) :
    Resume.PlanCost e sig (Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf AdminP w e sig) 25 k b
      (fun _ c => HighCert.Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
        ∃ y, Start 0x123fe48 0x123fe90 h (view b) y ∧ Matches y (view c)) := by
  refine (followOther (i := k) (sig := sig) (fun _ hp => AdminP.input hp) handler ready.toReady
    state (openA (fun _ hp => AdminP.area hp) pc sp di tail hh) (.refl _)).history.weaken ?_
  rintro j c ⟨path,_,rd,kc,kp,dk,_,y,hy,mt⟩
  exact ⟨TxComplete.readyAfter ready rd kp (path.map fun _ _ _ _ _ s => s.1.1.kernel),kc,kp,dk,
    y,hy,mt⟩

theorem openAt {c : Kernel.Spec.Ena.DestroyCommand} {x : View} (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e b) (state : KernelState b)
    (call : Destroy.AtAdmin c 0x123fe90 x (view b))
    (tail : memLoad (view b).ram 0x62a9e0 16 = BitVec.ofNat 16 h) (hh : h < 13) :
    Resume.PlanCost e sig (Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf AdminP w e sig) 25 k b
      (fun _ c => HighCert.Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
        ∃ y, Start 0x123fe48 0x123fe90 h (view b) y ∧ Matches y (view c)) :=
  openPlan handler ready state call.pc (call.sp.trans (by decide)) call.cmd tail hh

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
