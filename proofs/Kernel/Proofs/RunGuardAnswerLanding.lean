import Kernel.Proofs.RunGuardAnswerFreshRoute

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k l : Nat} {a b c : PlatformState} {i : Fin 16} {v ip sp : Addr}

theorem RestartVisit.savedImageFrame (out : RestartVisit w e sig i ip sp k b l c) (u : Fin 16) :
    Frame (fun p => RoleLoader.SavedRegion u p ∨ FxState.Save.region u p)
      b.cpu.external c.cpu.external := by
  obtain ⟨_,_,y,z,_,_,restore,pop,_,_,visit,_⟩ := out
  let P := fun p => RoleLoader.SavedRegion u p ∨ FxState.Save.region u p
  have limits {p : Addr} (hp : P p) :
      0x20d210 + 912*u.val ≤ p.toNat ∧ p.toNat < 0x20d210 + 912*u.val + 744 ∧
      (p.toNat < 0x20d210 + 912*u.val + 688 ∨ 0x20d210 + 912*u.val + 728 ≤ p.toNat) := by
    unfold P RoleLoader.SavedRegion FxState.Save.region Window at hp
    rw [RoleLoader.proc_nat] at hp
    omega
  have fr : Frame P b.cpu.external y.ram := by
    apply restore.frame.mono
    intro p hp
    have := limits hp
    unfold OutsideRestore OutsideTF stackTF Window
    rw [mode_nat]
    simp only [BitVec.reduceToNat]
    by_cases eq : i.val = u.val <;> omega
  have flags : Frame P y.ram z.ram := by
    rw [pop.ram]
    unfold flagsRam
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro p hp lo hi
    have := limits hp
    simp only [BitVec.reduceToNat] at lo hi
    omega
  refine (fr.trans flags).trans (visit.entered.frame.mono ?_)
  intro p hp
  have := limits hp
  exact Workspace.input (.inl ⟨by omega,by omega⟩)

theorem RestartVisit.atUser (out : RestartVisit w e sig i ip sp k b l c)
    (mx : FxState.ValidMXCSR c.cpu.MXCSR)
    (word : WordAt b.cpu.external 0x1200018 0x00cf13000000ffff) :
    UserRun.AtUser w sig l i c := by
  obtain ⟨_,_,_,_,path,_,_,_,_,_,entry,_⟩ := out
  exact entry.atUser (entry.data.mxcsr ▸ mx) ((UserRun.TableFrame.block path).gdt word)

end Kernel.Proofs.Direct.SlotModel.Schedule

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (CheckedTick PeerImage PeerFrame PeerState ResourceBytes UserResources LaterUser)
open Schedule (Logged Recorded)
open SlotModel.Schedule (RestartVisit FreshStep InstallBytes resourceFresh)
open SlotModel.SysTransition (heldOther heldIret restoredOwners poppedOwners OwnerBytes)
open ProcessRun (field_nat)
open RunService (DriverWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k j l t : Nat} {i v : Fin 16} {ip entry sp : Addr}

theorem restartFrame (out : RestartVisit w e sig v entry sp l y t z) (ne : v ≠ i) :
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

theorem restartDriver (hw : valid w) (out : RestartVisit w e sig i ip sp k x j y) :
    Frame DriverWord x.cpu.external y.cpu.external := by
  obtain ⟨_,z,_,_,_,_,restore,pop,mt,_,entry,_⟩ := out
  have before : Frame DriverWord x.cpu.external z.cpu.external :=
    DmaRun.Dual.popped_frame (x := x) (y := z) (.refl _) restore pop mt
  exact before.trans (entry.stable.mono fun _ hp => Inputs.stable hw (DriverWord.input hp))

namespace InstalledSurvivor
variable (p : InstalledSurvivor w e sig b v l y)
include p

theorem restartPeers (ctx : RoleLoader.Context y.cpu.external v entry sp)
    (out : RestartVisit w e sig v entry sp l y t z) : PeerState v z := by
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
  have keep := restartFrame out (Ne.symm other)
  obtain ⟨img,status⟩ := p.peers a (keep.live live)
  exact ⟨img.carry keep,status.frame keep⟩

theorem restartResources (tail : Span e sig (Logged e sig (FreshStep w e sig)) l y t z)
    (out : RestartVisit w e sig v entry sp l y t z) : UserResources w z := by
  obtain ⟨_,_,_,_,_,_,rest,pop,_,_,back,_⟩ := out
  have fr := (FsRun.TableBytes.popped rest pop).trans
    (back.entered.frame.mono fun _ hp => hp.records.input)
  have h := p.resources
  exact h.keep (h.tables.of_present fr back.support.present)
    (resourceFresh p.boot.1 p.boot.2.1 h.io h.dma tail)
    ((ResourceBytes.popped rest pop).trans (back.entered.frame.mono fun _ hp => hp.records.input))

theorem restartArrival (ctx : RoleLoader.Context y.cpu.external v entry sp)
    (tail : Span e sig (Logged e sig (FreshStep w e sig)) l y t z)
    (out : RestartVisit w e sig v entry sp l y t z) :
    Here w e sig b t z ∧ LaterUser w e sig b t z v := by
  have hb := p.boot
  obtain ⟨cov,atY,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  obtain ⟨device,reg⟩ := p.common.device.guarded hb cov
    (tail.map fun _ _ _ _ _ s => .recordedFresh hb.1 s) (restartDriver hb.1 out) p.registered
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
  have peers := p.restartPeers ctx out
  have res := p.restartResources tail out
  obtain ⟨_,_,_,_,_,_,restore,pop,_,_,hit,_⟩ := out
  have user := FsRun.iret_user p.common.files p.common.balanced p.common.ends
    p.start.active p.owner.runnable restore pop hit.entered cpu next.roles next.channels tables device fixN
  have full := p.edges.trans (tail.map (Q := RunEdge w e sig)
    fun _ _ _ _ _ s => (s.1.1.tick b (fun _ _ => s.1.2.control.text s.1.1.checked.priv)).step)
  have cur := user.cpu.sinceBoot hb full
  exact ⟨⟨hb,cur.covered,cur.atIndex,⟨cur.inv.1,.stop (.user user)⟩,cur.intact,cur.cfg⟩,
    user,reg,peers,res⟩

end InstalledSurvivor
end Kernel.Proofs.Direct.RunGuardCold
