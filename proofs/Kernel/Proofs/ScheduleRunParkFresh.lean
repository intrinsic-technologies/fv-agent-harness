import Kernel.Proofs.ScheduleRunParkLanding

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (CheckedRest PeerImage PeerState LaterUser)
open Schedule (Logged Recorded)
open SlotModel.Schedule (FreshVisit FreshStep fresh_plan_logged RestartVisit)
open SlotModel.SysTransition (restoredOwners poppedOwners OwnerBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b y z : PlatformState} {l t : Nat} {v : Fin 16} {ret entry sp : Addr} {o : StepObs}

theorem parkFreshChecks (step : Logged e sig (FreshStep w e sig) l y z o) :
    CheckedRest w e sig b l y z o ∧ RunIngress.PairedAll w e sig b l y z o := by
  refine ⟨⟨⟨step.1.1.tick b (fun _ _ => step.1.2.control.text step.1.1.checked.priv),
    KeyHandoff.GuardCheck.fresh step.1.1⟩,
    .inl (NicAdmin.Mac.returned step.1.1.checked step.1.2.safe)⟩,?_⟩
  exact RunIngress.PairedAll.any (.inr (.inr (.inr (.inr (.inl step.1.1)))))

theorem ParkLanding.firstPeers (p : ParkLanding w e sig b v 0x2070b2 l y)
    (ctx : RoleLoader.Context y.cpu.external v entry sp)
    (out : FreshVisit w e sig v entry sp l y t z) : PeerState v z := by
  have visit := out
  obtain ⟨_,_,_,_,_,_,restore,pop,_,_,hit,_⟩ := visit
  have owners := ((restoredOwners restore).trans (poppedOwners pop)).trans
    (hit.entered.frame.mono fun _ hp => hp.input)
  have fp : Inside OwnerBytes 0x20d1f8 4 :=
    ⟨SlotModel.fpuOwner.1,SlotModel.fpuOwner.2.1,fun _ low high => .inr ⟨low,high⟩⟩
  refine ⟨(owners.load (n := 32) fp).trans p.start.owned,
    Registry.launch_reset restore pop hit.entered,
    (PeerImage.loaded ctx).frame (out.savedImageFrame v),?_⟩
  intro a other live
  have keep := freshFrame out (Ne.symm other)
  obtain ⟨img,status⟩ := p.peers a (keep.live live)
  exact ⟨img.carry keep,status.frame keep⟩

theorem ParkLanding.firstArrival (p : ParkLanding w e sig b v 0x2070b2 l y)
    (ctx : RoleLoader.Context y.cpu.external v entry sp)
    (tail : Span e sig (Logged e sig (FreshStep w e sig)) l y t z)
    (out : FreshVisit w e sig v entry sp l y t z) :
    Here w e sig b t z ∧ LaterUser w e sig b t z v := by
  have hb := p.boot
  obtain ⟨cov,atY,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  obtain ⟨device,reg⟩ := p.common.device.fresh hb cov tail out p.registered
  obtain ⟨owner,channels⟩ := p.common.channels
  have old : Registry.ChannelState (traceWith e sig b) l owner :=
    ⟨p.seen,p.common.roles,channels⟩
  have next := old.framed (P := Recorded e sig (FreshStep w e sig))
    atY cov tail (fun s => ⟨s.2.roles,s.2.files⟩)
  have fixN := ProcessDescriptors.Fixed.framed p.common.fixed p.seen (P := Recorded e sig (FreshStep w e sig))
    atY cov tail (fun s => ⟨s.2.roles,s.2.files⟩)
  have tables := tail.fold (fun _ a => UserRun.TableFrame b a) p.common.tables
    fun _ _ _ _ prev _ step => prev.trans step.1.1.tables
  have cpu := out.atUser (Logged.mxcsr tail p.mxcsr) (p.common.tables.gdt (UserInstr.placeholder_boot hb))
  have peers := p.firstPeers ctx out
  have res := p.resources.fresh hb tail out
  obtain ⟨_,_,_,_,_,_,restore,pop,_,_,hit,_⟩ := out
  have user := FsRun.iret_user p.common.files p.common.balanced p.common.ends
    p.start.active p.owner.runnable restore pop hit.entered cpu next.roles next.channels tables device fixN
  have full := p.edges.trans (tail.map (Q := RunEdge w e sig)
    fun _ _ _ _ _ s => (s.1.1.tick b (fun _ _ => s.1.2.control.text s.1.1.checked.priv)).step)
  have cur := user.cpu.sinceBoot hb full
  exact ⟨⟨hb,cur.covered,cur.atIndex,⟨cur.inv.1,.stop (.user user)⟩,cur.intact,cur.cfg⟩,
    user,reg,peers,res⟩

theorem ParkLanding.restarted (p : ParkLanding w e sig b v 0x2071d0 l y) :
    InstalledSurvivor w e sig b v l y :=
  ⟨p.boot,p.edges,p.seen,p.selected,p.start,p.outer,p.ordinary,p.mxcsr,p.prior,
    p.run,p.peers,p.common,p.registered,p.resources⟩

end Kernel.Proofs.Direct.RunGuardCold
