import Kernel.Proofs.FamilyVectorIOStrongTop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRun (Records)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a c : PlatformState} {u : Option (Fin 16)} {ret sp : Addr} {idle flag : Bool}
  {first n k j l : Nat} {i : Fin 16} {J : Addr → UInt8 → Prop} {m m' : Ram}

abbrev ReadvKeptHigh (p : Addr) : Prop :=
  Inputs p ∧ 0x62a980 ≤ p.toNat ∧ p.toNat < 2^32 ∧ ¬ (0x123fc00 ≤ p.toNat ∧ p.toNat < 0x1240000)

omit [Kernel.Proofs.NetworkConfig] in
theorem area_highV {p : Addr} (hb : BootPT.area p) : ReadvKeptHigh p := by
  have inp := Inputs.tables hb
  unfold BootPT.area at hb
  exact ⟨inp,by omega,by omega,by omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem driver_highV {p : Addr} (hp : RunService.DriverWord p) : ReadvKeptHigh p := by
  have r := hp.range
  exact ⟨hp.input,by omega,by omega,by omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem readvLow (st : sp = 0x123fec8 ∨ sp = 0x123fea8) {p : Addr} (h : SysTransition.ReadKeptLow p) :
    Untouched (sp-376) p := by
  have bnd := retryFrame st
  obtain ⟨lo,hi⟩ := h
  exact ⟨Records.input ⟨lo,by omega⟩,.inl (by omega),by omega,
    fun win => by unfold Window at win; omega,.inl hi⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem readvHigh (st : sp = 0x123fec8 ∨ sp = 0x123fea8) {p : Addr} (h : ReadvKeptHigh p) :
    Untouched (sp-376) p := by
  have bnd := retryFrame st
  have tb : 0x123fd30 ≤ (sp-376).toNat := by rcases st with rfl | rfl <;> decide
  obtain ⟨inp,lo,hi,away⟩ := h
  exact ⟨inp,by omega,hi,fun win => by unfold Window at win; omega,.inr (by omega)⟩

theorem readvKeptFrame {t : Addr}
    (res : HighCert.TrapResult (fun _ => False) w e a (ReadvDoneS w t ret (view a)) c) :
    Frame (Untouched t) a.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,_,_,y,out,rel,_⟩ := res
  exact out.done.untouched.trans (rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp.1)

theorem readvLowFrame (st : sp = 0x123fec8 ∨ sp = 0x123fea8)
    (res : HighCert.TrapResult (fun _ => False) w e a (ReadvDoneS w (sp-376) ret (view a)) c) :
    Frame SysTransition.ReadKeptLow a.cpu.external c.cpu.external :=
  (readvKeptFrame res).mono fun _ hp => readvLow st hp

theorem readvHighFrame (st : sp = 0x123fec8 ∨ sp = 0x123fea8)
    (res : HighCert.TrapResult (fun _ => False) w e a (ReadvDoneS w (sp-376) ret (view a)) c) :
    Frame ReadvKeptHigh a.cpu.external c.cpu.external :=
  (readvKeptFrame res).mono fun _ hp => readvHigh st hp

theorem TrapResult.done {t : Addr}
    (res : HighCert.TrapResult (fun _ => False) w e a (ReadvDoneS w t ret (view a)) c) :
    HighCert.TrapResult (fun _ => False) w e a (ReadvDone t ret (view a)) c := by
  obtain ⟨r,s,k,d,ca,ba,y,out,rel,fr⟩ := res
  exact ⟨r,s,k,d,ca,ba,y,out.done,rel,fr⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem readvPreserved (low : Frame SysTransition.ReadKeptLow m m') (high : Frame ReadvKeptHigh m m') (v : Fin 16) :
    Assembly.Slice.PeerFrame v m m' := by
  refine ⟨fun p hp => ?_,fun p hp => ?_,fun off h => ?_⟩
  · rcases hp with hb | hw
    · exact high p (area_highV hb)
    · have := Kernel.Proofs.Direct.Schedule.procTF_nat v
      have := v.isLt
      unfold Window at hw
      exact low p ⟨by omega,by omega⟩
  · have e : (FxState.slot v).toNat = 0x20d210 + 912 * v.val := RoleLoader.proc_nat v
    have := v.isLt
    unfold FxState.Save.region Window at hp
    exact low p ⟨by omega,by omega⟩
  · rcases h with rfl | rfl
    · exact low.load (SysTransition.field_inside v (by decide))
    · exact low.load (SysTransition.field_inside v (by decide))

theorem readvEffects (facts : RunGuardCold.ParkFacts w e sig b u ret flag j a)
    (st : sp = 0x123fec8 ∨ sp = 0x123fea8)
    (secure : Span e sig (HighCert.TrapSecure (fun _ => False) J w e sig) j a l c)
    (res : HighCert.TrapResult (fun _ => False) w e a (ReadvDoneS w (sp-376) 0x20858a (view a)) c) :
    RunGuardCold.ParkEffects w a c := by
  have low := readvLowFrame st res
  have high := readvHighFrame st res
  obtain ⟨_,_,kb,_,_,backing,y,out,rel,_⟩ := res
  have mem : Frame Inputs y.ram (view c).ram :=
    rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp
  have tab : FsRun.RuntimeTables w c.cpu.external :=
    out.tables.frame (mem.mono fun _ hp => FsRun.Records.input hp)
  have ch : FsRun.SameChannels a.cpu.external c.cpu.external :=
    out.chan.trans
      (FsRun.TableBytes.channels (mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)))
  have desc : UserRun.TableFrame a c := HighCert.TrapSecure.tables secure
  have state (v : Fin 16) : Schedule.stateWord c.cpu.external v = Schedule.stateWord a.cpu.external v :=
    SysTransition.readState low v
  have prior (v : Fin 16) (live : Transport.live ProcessRun.lm c v) : Transport.live ProcessRun.lm a v :=
    RunGuardCold.parkLive (nr := 2) (.inl (state v)) live
  have own : Schedule.owner c.cpu.external = Schedule.owner a.cpu.external :=
    low.load (SysTransition.low_inside (q := 0x20d1f8) (len := 4) (by decide) (by decide))
  have image : UserState.Image c.cpu.external := facts.image.frame (by
    intro p hp
    rcases hp with hb | hd
    · exact high p (area_highV hb)
    · exact desc p hd)
  have io : DwordCompare.Write.Resources c.cpu.external :=
    facts.resources.io.keep (low.mono fun _ hq => SysTransition.layout_low hq) fun q _ hq => backing q hq
  have root : Frame (Direct.Window 0x20d010 8) a.cpu.external c.cpu.external :=
    low.mono fun _ hq => by
      unfold Window at hq
      exact ⟨by omega,by omega⟩
  have resources : Assembly.Slice.UserResources w c :=
    facts.resources.transfer tab io root (fun q hq => backing q (facts.resources.dma q hq))
      (fun v live => .inl ⟨prior v live,low.load (SysTransition.field_inside v (by decide))⟩)
      (fun v live => (facts.resources.brk v (prior v live)).frame (low.mono fun _ hq => SysTransition.brk_low v hq))
  exact ⟨own,image,fun p hp => high p (driver_highV hp),ch,tab.files,tab.balanced,tab.ends,desc,
    HighCert.TrapSecure.memory secure kb facts.common.memory,resources⟩

end Kernel.Proofs.Direct.SlotModel.VectorIO
