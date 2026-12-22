import Kernel.Proofs.SysTransitionReadParkReturn
import Kernel.Proofs.NicAdminMacWriteTrap
import Kernel.Proofs.NicAdminMacWritePost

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
  {m m' : Ram} {y : View}

def WriteFileCalls : Prop :=
  ∀ {w : InitialWorld} {C : Prop} {i : Fin 16} {s ret : Addr} {x : View}, valid w →
    (C → i ≠ 0) → DwordCompare.Write.Source w i s ret x →
    DwordCompare.Write.FileCallsTameP w C x i s ret

omit [Kernel.Proofs.NetworkConfig] in
theorem write_retry_caller (st : sp = 0x123fec8 ∨ sp = 0x123fea8) {x : View}
    (pc : x.pc = 0x202720) (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i)
    (ptr : x.regs[4] = sp) (ret : memLoad x.ram sp 64 = 0x20858a) :
    DwordCompare.Write.Caller i (sp-104+80) 0x20858a x ∧ DwordCompare.Write.CopyArea (sp-104) ∧
      0x1220040 ≤ (sp-104).toNat := by
  rcases st with rfl | rfl
  all_goals
    refine ⟨⟨pc,proc,?_,⟨by decide,by decide⟩,?_,by decide⟩,⟨by decide,by decide⟩,by decide⟩
    · rw [ptr]; decide
    · simp only [BitVec.reduceSub,BitVec.reduceAdd]
      exact ret

theorem ParkHandler.writeEntry
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (Schedule.roundSlot first n) x.cpu.external 14 = 1) :
    HighCert.Ready w e a ∧ DwordCompare.Write.Source w (Schedule.roundSlot first n)
      (Schedule.retrySp idle - 104) 0x20858a (view a) := by
  have r := h.facts.resources
  have pc : (view a).pc = 0x202720 := by
    have p := h.atHandler.pc
    rw [show procWord (Schedule.roundSlot first n) (view x).ram 14 = 1 from nr] at p
    exact p
  obtain ⟨call,area,deep⟩ := write_retry_caller (retrySp_cases idle) pc h.atHandler.proc
    h.atHandler.spAt h.atHandler.ret
  exact ⟨HighCert.Ready.ofImage h.facts.ready h.facts.image r.dma,
    ⟨⟨call,area,r.io.data,h.facts.image.slots _,r.io.slots _,h.facts.ready.present⟩,deep,r.tables,
      r.io.layout,r.io.pool⟩⟩

def WriteInputs (q : Addr) : Prop := Inputs q ∧ DwordCompare.Write.WriteKept q

omit [Kernel.Proofs.NetworkConfig] in
theorem write_inside {q : Addr} {len : Nat} (base : Inside Inputs q len)
    (hi : q.toNat + len ≤ 0x211d60) : Inside WriteInputs q len :=
  ⟨base.1,base.2.1,fun p l h => ⟨base.2.2 p l h,Or.inl (by omega)⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem writeReturning (st : sp = 0x123fec8 ∨ sp = 0x123fea8)
    (src : DwordCompare.Write.Source w i (sp-104) 0x20858a (view a))
    (out : DwordCompare.Write.RawPost w (view a) i (sp-104) 0x20858a y) :
    Returning sp WriteInputs (view a) y := by
  obtain ⟨_,abi⟩ := out.abi
  refine ⟨abi.pc,?_,abi.retrySaves,(out.caller src).mono ?_,
    (out.kept src).mono fun _ hp => hp.2,
    write_inside (currentSlot.mono fun _ hp => hp.input) (by decide),
    fun u => write_inside (rootAddr.input u) (rootAddr.bounds u).2⟩
  · rw [abi.sp]
    rcases st with rfl | rfl <;> decide
  · intro p hp
    unfold RetryStack at hp
    unfold DwordCompare.Write.CallerWindow
    rcases st with rfl | rfl <;> simp only [BitVec.reduceToNat,BitVec.reduceSub,BitVec.reduceAdd] at * <;>
      omega

theorem writeRetryReturn (st : sp = 0x123fec8 ∨ sp = 0x123fea8)
    (back : UserRun.TrapBacked a.cpu.external)
    (src : DwordCompare.Write.Source w i (sp-104) 0x20858a (view a))
    (res : HighCert.TrapResult (fun _ => False) w e a
      (DwordCompare.Write.RawPost w (view a) i (sp-104) 0x20858a) c) :
    FaultDispatch.RetryReturn w e sp a c :=
  retryReturnOfResult st back (fun _ hp => hp.1) res fun _ out => writeReturning st src out

theorem writeKeptFrame (src : DwordCompare.Write.Source w i s ret (view a))
    (res : HighCert.TrapResult D w e a (DwordCompare.Write.RawPost w (view a) i s ret) c) :
    Frame WriteInputs a.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,_,_,y,out,rel,_⟩ := res
  exact ((out.kept src).mono fun _ hp => hp.2).trans
    (rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp.1)

omit [Kernel.Proofs.NetworkConfig] in
theorem writeLowFrame (fr : Frame WriteInputs m m') : Frame ReadKeptLow m m' :=
  fr.mono fun _ hq => ⟨FsRun.Records.input ⟨hq.1,by omega⟩,Or.inl hq.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem writeBootFrame (fr : Frame WriteInputs m m') : Frame BootPT.area m m' :=
  fr.mono fun _ hq => ⟨Inputs.tables hq,Or.inr hq⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem peerFrameOf (low : Frame ReadKeptLow m m') (boot : Frame BootPT.area m m') (v : Fin 16) :
    Assembly.Slice.PeerFrame v m m' := by
  refine ⟨fun p hp => ?_,fun p hp => ?_,fun off h => ?_⟩
  · rcases hp with hb | hw
    · exact boot p hb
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

theorem parkEffectsOf (facts : RunGuardCold.ParkFacts w e sig b u ret flag j a)
    (secure : Span e sig (HighCert.TrapSecure (fun _ => False) J w e sig) j a l c)
    (kb : Kept a c) (backing : Direct.HighCert.Backing a.cpu.external c.cpu.external)
    (low : Frame ReadKeptLow a.cpu.external c.cpu.external)
    (boot : Frame BootPT.area a.cpu.external c.cpu.external)
    (driver : Frame RunService.DriverWord a.cpu.external c.cpu.external)
    (tab : FsRun.RuntimeTables w c.cpu.external)
    (ch : FsRun.SameChannels a.cpu.external c.cpu.external) :
    RunGuardCold.ParkEffects w a c := by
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
    · exact boot p hb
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
  exact ⟨own,image,driver,ch,tab.files,tab.balanced,tab.ends,desc,
    HighCert.TrapSecure.memory secure kb facts.common.memory,resources⟩

theorem writeDriverFrame (src : DwordCompare.Write.Source w i s ret (view a))
    (res : HighCert.TrapResult D w e a (DwordCompare.Write.RawPost w (view a) i s ret) c) :
    Frame RunService.DriverWord a.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,_,_,y,out,rel,_⟩ := res
  exact ((out.driver src).mono fun _ hp => by
      have r := hp.range
      exact ⟨r.1,r.2⟩).trans
    (rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp.input)

end Kernel.Proofs.Direct.SlotModel.SysTransition
