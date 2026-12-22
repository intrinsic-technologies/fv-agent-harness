import Kernel.Proofs.RunGuardRecurringScan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (PeerFrame PeerImage PeerState)
open Schedule (Logged)
open SlotModel.Schedule (PeerChanged ChangeBytes FreshStep FreshVisit InstallBytes fresh_plan_logged
  stateWord ParkedBytes HeldBytes)
open SlotModel.SysTransition (PidPending heldOther heldIret restoredOwners poppedOwners OwnerBytes)
open ProcessRun (field_load field_nat)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {j k l t n cost : Nat} {i v : Fin 16} {ip entry sp addr : Addr}

theorem restoreFresh (env : EnvValid c6iMetalLayout e)
    (ch : PeerChanged w e sig i v 0x2070b2 addr l x y) (ne : i ≠ v)
    (ctx : RoleLoader.Context x.cpu.external v entry sp)
    (lo : entry.toNat < 2^47) (hi : sp.toNat < 2^47) :
    Resume.PlanCost e sig (Logged e sig (FreshStep w e sig)) 157 l y
      (FreshVisit w e sig v entry sp l y) := by
  have ready := ctx.frame (ch.frame.mono fun _ hp => ChangeBytes.context (Ne.symm ne) hp)
  have r := ch.atRestore
  have start := fresh_plan_logged (k := l) (sig := sig) env ch.selected r.pc r.saved.off r.saved.tf
    r.sp ch.outer ready lo hi
  refine (Logged.lift (Q := FreshStep w e sig) start.history (fun step => .inl step)).bind
    (m := 1) ?_
  rintro u a ⟨path,_,sel,_,data,d,⟨c,rest,pop,stack,zero⟩,mt⟩
  have ordinary := data.ordinary ch.ordinary
  have final := Schedule.UserReturn.enter_selected_logged (k := u) (sig := sig)
    env sel ordinary pop mt stack lo
  apply (Logged.lift (Q := FreshStep w e sig) final.history (fun step => .inr step)).weaken
  rintro _ _ ⟨tail,_,out⟩
  exact ⟨u,a,c,d,Logged.span path,sel,rest,pop,mt,Logged.span tail,out,out.entered.rax.trans zero⟩

theorem freshFrame (out : FreshVisit w e sig v entry sp l y t z) (ne : v ≠ i) :
    PeerFrame i y.cpu.external z.cpu.external := by
  have fr := out.savedImageFrame i
  refine ⟨?_,fr.mono fun _ hp => .inr hp,?_⟩
  · obtain ⟨_,_,_,_,_,_,restore,pop,_,_,hit,_⟩ := out
    exact ((heldOther restore ne).trans (heldIret pop i)).trans
      (hit.entered.frame.mono fun _ hp => hp.input)
  intro off word
  have area := InstallBytes.field i (off := off) (len := 8) (by omega)
  apply fr.load
  refine ⟨area.1,area.2.1,?_⟩
  intro a low high
  rw [field_nat i (by omega : off ≤ 912)] at low high
  left
  right
  unfold Window
  rw [RoleLoader.proc_nat]
  omega

end Kernel.Proofs.Direct.RunGuardCold
