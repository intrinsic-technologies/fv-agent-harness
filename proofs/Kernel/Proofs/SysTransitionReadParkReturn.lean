import Kernel.Proofs.ProcessRingsReadPlan
import Kernel.Proofs.SysTransitionReadPark
import Kernel.Proofs.SysTransitionTrapOrigin
import Kernel.Proofs.RunServiceParkEffects
import Kernel.Proofs.PrepQuietReadTables
import Kernel.Proofs.FsRecoverySliceJoin
import Kernel.Proofs.HighCertSession
import Kernel.Proofs.HighCertBook
import Kernel.Proofs.FlowCertAssemblyPeerFrame
import Kernel.Proofs.ScheduleRunHeld
import Kernel.Proofs.RoleLoaderFields
import Kernel.Proofs.FxStateStores
import Kernel.Proofs.ProcessRunGetpid
import Kernel.Proofs.RunServiceExit
import Kernel.Proofs.UserAllocRunBounds
import Kernel.Proofs.DwordCompareWriteResources
import Kernel.Proofs.UserFaultContext
import Kernel.Proofs.SysTransitionReadBodyPublic

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {b x a c : PlatformState} {u : Option (Fin 16)} {ret s sp : Addr} {idle flag : Bool}
  {first n k j l : Nat} {i : Fin 16} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {Q : View → Prop} {m m' : Ram}

theorem readTrapPlanK (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e a)
    (seg : Trap.Segments a) (Ci : C → i ≠ 0)
    (h : SysRead.Caller s ret (view a)) (st : SysRead.Stack s)
    (ctx : SysRead.Resident a.cpu.external i) (fs : SysRead.Files w a.cpu.external)
    (arg : (view a).regs[7] = Transport.proc KernelLinkMap.pinned i) (hret : ret ≠ 0x202520)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (CodeCheck (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig
        (WithRows (TameKcR C (NonRow ParkKeep) e sig) w e sig j a)) n j a
      (fun _ c => HighCert.TrapResult (fun _ => False) w e a (SysRead.Post i s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨pending,n,cert⟩ := SysRead.Secure.sys_readTameP ready.world Ci h st ctx fs arg
  have pos : pending = false → 0 < n := by
    rintro rfl
    rcases n with _ | n
    · cases cert with
      | done p =>
        change SysRead.Post i s ret (view a) (view a) at p
        exact absurd (p.back.pc.symm.trans h.pc) hret
    · omega
  have code := ATrackTP.trapCodeR (e := e) (sig := sig) cert
  have plan := followCodeK (I := fun _ _ => True) (i := j) code (Trap.handler (sig := sig) he)
    ready seg (.refl _) (.refl _) (UserCopy.Bulk.slotStores.protects ready.world true i)
    Direct.HighCert.Policy.none trivial (fun p => TameKcR.pause p fun _ hp => hp.nmi) kc
  refine extendReadPlain (C := C) (pending := pending) (n := n)
    (Q := SysRead.Post i s ret (view a)) .parked (Trap.handler he)
    (UserCopy.Bulk.slotStores.protects ready.world true i) ReadRowCheck.toR ?_ pos
  refine Resume.PlanCost.weaken (Resume.PlanCost.map plan
    (fun _ _ _ _ _ step => CodeCheck.readRowsR ready.world .parked step)) ?_
  rintro _ _ ⟨⟨_,res⟩,code⟩
  exact ⟨res,code⟩

theorem parkCode (facts : RunGuardCold.ParkFacts w e sig b u ret flag j a) :
    Direct.SysTransition.kernelCode a.cpu.CS := by
  rcases facts.origin with ⟨_,ks⟩ | ⟨_,_,ctx⟩
  · exact ks.cs
  · exact Or.inl ctx.cs

abbrev ReadKeptLow (p : Addr) : Prop := 0x20d000 ≤ p.toNat ∧ p.toNat < 0x211d60

abbrev ReadKeptHigh (p : Addr) : Prop :=
  Inputs p ∧ 0x62a980 ≤ p.toNat ∧ p.toNat < 2^32 ∧ ¬ (0x123fe00 ≤ p.toNat ∧ p.toNat < 0x1240000)

omit [Kernel.Proofs.NetworkConfig] in
theorem readLow (st : sp = 0x123fec8 ∨ sp = 0x123fea8) {p : Addr} (h : ReadKeptLow p) :
    Inputs p ∧ SysRead.untouched (sp-56) p := by
  obtain ⟨lo,hi⟩ := h
  refine ⟨FsRun.Records.input ⟨lo,by omega⟩,⟨?_,?_⟩,by omega,.inl hi⟩
  all_goals rcases st with rfl | rfl <;> unfold Window <;>
    (try simp only [BitVec.reduceToNat,BitVec.reduceSub]) <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem readHigh (st : sp = 0x123fec8 ∨ sp = 0x123fea8) {p : Addr} (h : ReadKeptHigh p) :
    Inputs p ∧ SysRead.untouched (sp-56) p := by
  obtain ⟨inp,lo,hi,away⟩ := h
  refine ⟨inp,⟨?_,?_⟩,hi,.inr (by omega)⟩
  all_goals rcases st with rfl | rfl <;> unfold Window <;>
    (try simp only [BitVec.reduceToNat,BitVec.reduceSub]) <;> omega

theorem readKeptFrame (res : HighCert.TrapResult D w e a (SysRead.Post i s ret (view a)) c) :
    Frame (fun q => Inputs q ∧ SysRead.untouched s q) a.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,_,_,y,out,rel,_⟩ := res
  exact (out.untouched.mono fun _ hp => hp.2).trans
    (rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp.1)

theorem readLowFrame (st : sp = 0x123fec8 ∨ sp = 0x123fea8)
    (res : HighCert.TrapResult D w e a (SysRead.Post i (sp-56) ret (view a)) c) :
    Frame ReadKeptLow a.cpu.external c.cpu.external :=
  (readKeptFrame res).mono fun _ hp => readLow st hp

theorem readHighFrame (st : sp = 0x123fec8 ∨ sp = 0x123fea8)
    (res : HighCert.TrapResult D w e a (SysRead.Post i (sp-56) ret (view a)) c) :
    Frame ReadKeptHigh a.cpu.external c.cpu.external :=
  (readKeptFrame res).mono fun _ hp => readHigh st hp

omit [Kernel.Proofs.NetworkConfig] in
theorem low_inside {q : Addr} {len : Nat} (lo : 0x20d000 ≤ q.toNat) (hi : q.toNat + len ≤ 0x211d60) :
    Inside ReadKeptLow q len :=
  ⟨by omega,by omega,fun _ l h => ⟨by omega,by omega⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem field_inside (v : Fin 16) {off len : Nat} (h : off + len ≤ 912) :
    Inside ReadKeptLow (ProcessRun.fieldAddr v off) len := by
  have e := ProcessRun.field_nat v (off := off) (by omega)
  have := v.isLt
  exact ⟨by omega,by omega,fun _ l hi => ⟨by omega,by omega⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem area_high {p : Addr} (hb : BootPT.area p) : ReadKeptHigh p := by
  have inp := Inputs.tables hb
  unfold BootPT.area at hb
  exact ⟨inp,by omega,by omega,by omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem driver_high {p : Addr} (hp : RunService.DriverWord p) : ReadKeptHigh p := by
  have r := hp.range
  exact ⟨hp.input,by omega,by omega,by omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem layout_low {p : Addr} (hp : DwordCompare.Write.layoutByte p) : ReadKeptLow p := by
  rcases hp with h | h
  · unfold Window at h
    exact ⟨by omega,by omega⟩
  · unfold Direct.UserMap.layoutArea Window at h
    exact ⟨by omega,by omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem brk_low (v : Fin 16) {p : Addr} (hp : UserAlloc.brkArea v p) : ReadKeptLow p := by
  have := v.isLt
  unfold UserAlloc.brkArea Window at hp
  exact ⟨by omega,by omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem readPreserved (low : Frame ReadKeptLow m m') (high : Frame ReadKeptHigh m m') (v : Fin 16) :
    Assembly.Slice.PeerFrame v m m' := by
  refine ⟨fun p hp => ?_,fun p hp => ?_,fun off h => ?_⟩
  · rcases hp with hb | hw
    · exact high p (area_high hb)
    · have := Kernel.Proofs.Direct.Schedule.procTF_nat v
      have := v.isLt
      unfold Window at hw
      exact low p ⟨by omega,by omega⟩
  · have e : (FxState.slot v).toNat = 0x20d210 + 912 * v.val := RoleLoader.proc_nat v
    have := v.isLt
    unfold FxState.Save.region Window at hp
    exact low p ⟨by omega,by omega⟩
  · rcases h with rfl | rfl
    · exact low.load (field_inside v (by decide))
    · exact low.load (field_inside v (by decide))

omit [Kernel.Proofs.NetworkConfig] in
theorem readState (low : Frame ReadKeptLow m m') (v : Fin 16) :
    memLoad m' (ProcessRun.fieldAddr v 688) 32 = memLoad m (ProcessRun.fieldAddr v 688) 32 :=
  low.load (field_inside v (by decide))

theorem readEffects (facts : RunGuardCold.ParkFacts w e sig b u ret flag j a)
    (st : sp = 0x123fec8 ∨ sp = 0x123fea8)
    (secure : Span e sig (HighCert.TrapSecure (fun _ => False) J w e sig) j a l c)
    (res : HighCert.TrapResult (fun _ => False) w e a (SysRead.Post i (sp-56) 0x20858a (view a)) c) :
    RunGuardCold.ParkEffects w a c := by
  have low := readLowFrame st res
  have high := readHighFrame st res
  obtain ⟨_,_,kb,_,_,backing,y,out,rel,_⟩ := res
  have mem : Frame Inputs y.ram (view c).ram :=
    rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp
  have stk : SysRead.Stack (sp-56) := SysRead.retry_stack st
  have tab : FsRun.RuntimeTables w c.cpu.external :=
    (out.tables stk facts.resources.tables).frame (mem.mono fun _ hp => FsRun.Records.input hp)
  have ch : FsRun.SameChannels a.cpu.external c.cpu.external :=
    (out.channels stk).trans
      (FsRun.TableBytes.channels (mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)))
  have desc : UserRun.TableFrame a c := HighCert.TrapSecure.tables secure
  have state (v : Fin 16) : Schedule.stateWord c.cpu.external v = Schedule.stateWord a.cpu.external v :=
    readState low v
  have prior (v : Fin 16) (live : Transport.live ProcessRun.lm c v) : Transport.live ProcessRun.lm a v :=
    RunGuardCold.parkLive (nr := 0) (.inl (state v)) live
  have own : Schedule.owner c.cpu.external = Schedule.owner a.cpu.external :=
    low.load (low_inside (q := 0x20d1f8) (len := 4) (by decide) (by decide))
  have image : UserState.Image c.cpu.external := facts.image.frame (by
    intro p hp
    rcases hp with hb | hd
    · exact high p (area_high hb)
    · exact desc p hd)
  have io : DwordCompare.Write.Resources c.cpu.external :=
    facts.resources.io.keep (low.mono fun _ hq => layout_low hq) fun q _ hq => backing q hq
  have root : Frame (Direct.Window 0x20d010 8) a.cpu.external c.cpu.external :=
    low.mono fun _ hq => by
      unfold Window at hq
      exact ⟨by omega,by omega⟩
  have resources : Assembly.Slice.UserResources w c :=
    facts.resources.transfer tab io root (fun q hq => backing q (facts.resources.dma q hq))
      (fun v live => .inl ⟨prior v live,low.load (field_inside v (by decide))⟩)
      (fun v live => (facts.resources.brk v (prior v live)).frame (low.mono fun _ hq => brk_low v hq))
  exact ⟨own,image,fun p hp => high p (driver_high hp),ch,tab.files,tab.balanced,tab.ends,desc,
    HighCert.TrapSecure.memory secure kb facts.common.memory,resources⟩

theorem readOrigin (facts : RunGuardCold.ParkFacts w e sig b u ret flag j a)
    (res : HighCert.TrapResult D w e a Q c) (kc : Direct.SysTransition.kernelCode c.cpu.CS)
    (boot : Frame BootPT.area a.cpu.external c.cpu.external) :
    ((ret = 0x2070b2 ∨ (u = none ∧ ret = 0x2071d0)) ∧ KernelState c) ∨
      (u = none ∧ (ret = 0x20749b ∨ ret = 0x2071d0) ∧ FaultDispatch.Context w e c) := by
  rcases facts.origin with ⟨r,ks⟩ | ⟨none,r,ctx⟩
  · exact .inl ⟨r,KernelState.ofTrapResult ks res kc⟩
  · have back := res.trapBacked facts.back
    obtain ⟨post,_,kb,db,cb,_⟩ := res
    have ss : c.cpu.SS = a.cpu.SS := by
      rcases ctx.ss with kss | ⟨old,null⟩
      · exact (cb.ss kss).trans kss.symm
      · exact (cb.null old null).trans null.symm
    exact .inr ⟨none,r,ctx.transfer post.toReady back kb db (cb.cs ctx.cs) ss boot⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
