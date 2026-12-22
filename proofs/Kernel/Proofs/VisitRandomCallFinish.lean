import Kernel.Proofs.VisitRandomCallPaired
import Kernel.Proofs.RunGuardFreshRead
import Kernel.Proofs.RandomRunDriver

namespace Kernel.Proofs.Direct.SlotModel.RandomRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry Fresh IssuedCall PidStep)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (FreshKeep Replied toEntry)
open Kernel.Proofs.Direct.RandomRun (protectedByReturn)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat)
open Assembly.Slice (LaterUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {j n k l l2 : Nat} {i : Fin 16} {ip q : Addr} {x y : View}

theorem below_protected (m : Nat) (hq : q.toNat < 0x629300) : protectedByReturn i m q := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · unfold Window; omega
  · unfold Rng.OutsideState Window; omega
  · unfold Direct.RandomRun.outsideBuffer Window; omega
  · intro hit
    have := UserState.slot_high (s := i) hit
    omega

theorem stack_protected (m : Nat) (hm : m ≤ 4096) (lo : 0x123ff18 ≤ q.toNat)
    (hi : q.toNat < 0x1240000) : protectedByReturn i m q := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · unfold Window; omega
  · unfold Rng.OutsideState Window; omega
  · unfold Direct.RandomRun.outsideBuffer Window; omega
  · intro hit
    have := UserState.slot_high (s := i) hit
    omega

theorem keep_kept (hq : FreshKeep i q) : RandomRun.KeptInput i q := by
  obtain ⟨inp,out,reg⟩ := hq
  have bound : q.toNat < 0x211d60 ∨ (0x62a9d8 ≤ q.toNat ∧ q.toNat < 0x62a9ec) ∨
      (0x1a00000 ≤ q.toNat ∧ q.toNat < 0x21a00000) := by
    rcases reg with low | drv | pt
    · exact .inl low
    · exact .inr (.inl drv)
    · unfold BootPT.area at pt
      exact .inr (.inr pt)
  refine ⟨inp,out,⟨⟨?_,?_,?_⟩,?_⟩⟩
  · unfold Window; omega
  · unfold Rng.OutsideState Window; omega
  · unfold Direct.RandomRun.outsideBuffer Window; omega
  · intro hit
    have := UserState.slot_high (s := i) hit
    omega

variable [Kernel.Proofs.NetworkConfig]

/-- Common return path for synchronous bounded copies to a caller's buffer.
Only the saved registers and the footprint of the handler matter here. -/
theorem copyFinish {Q : View → Prop}
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (SysTransition.History.Step w e sig) k a l h)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h)
    (kp : SlotModel.Kept a h) (dk : SlotModel.DataKept a h)
    (fresh : Fresh i (view a) y)
    (saved : x.ram = SlotModel.SysTransition.pushed y)
    (bx : x.regs[3] = y.regs[3]) (stride : x.regs[15] = y.regs[15])
    (mt : Matches x (view h))
    (frAH : Frame (fun q => Inputs q ∧ SysTransition.OutsideCall i q) a.cpu.external h.cpu.external)
    (body : Span e sig (RunGuardCold.Fresh.Tick w e sig b) l h l2 c)
    (secure : Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
      (RandomRun.UserWrite i) w e sig) l h l2 c)
    (mxB : FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR)
    (res : SlotModel.HighCert.TrapResult (fun _ => False) w e h
      Q c)
    (effect : ∀ z, Q z → Direct.RandomRun.Returned (view h) z ∧
      Frame (protectedByReturn i (Direct.RandomRun.capped (view h).regs[2])) h.cpu.external z.ram)
    (kc2 : Direct.SysTransition.kernelCode c.cpu.CS) :
    Replied w e sig b j i ip l2 c := by
  have hw := ent.selected.ready.world
  have o := ent.origin
  have kst := SysTransition.KernelState.ofTrapResult kc res kc2
  obtain ⟨post,_,kept2,data2,_,backing,z,out,rel,_⟩ := res
  obtain ⟨back,protectedFrame⟩ := effect z out
  have cap := Direct.RandomRun.capped_bound (view h).regs[2]
  have frHC : Frame (fun q => Inputs q ∧
      protectedByReturn i (Direct.RandomRun.capped (view h).regs[2]) q)
      h.cpu.external c.cpu.external :=
    (protectedFrame.mono fun _ hq => hq.2).trans
      (rel.mem.mono fun _ hq => Direct.HighCert.Support.inputs _ hq.1)
  have low : ∀ {q : Addr}, Inputs q → q.toNat < 0x629300 →
      Inputs q ∧ protectedByReturn i (Direct.RandomRun.capped (view h).regs[2]) q :=
    fun inp hq => ⟨inp,below_protected _ hq⟩
  have keepAC : Frame (FreshKeep i) a.cpu.external c.cpu.external :=
    (frAH.mono fun _ hq => ⟨hq.1,hq.2.1⟩).trans
      (frHC.mono fun _ hq => ⟨hq.1,(keep_kept hq).returned _⟩)
  have steps : Span e sig (SlotModel.KernelChecked w e sig) k a l h :=
    hist.map fun _ _ _ _ _ s => s.request.kernel
  have rt : FsRun.RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => FsRun.Records.input hp)
  have rth : FsRun.RuntimeTables w h.cpu.external :=
    rt.fields (frAH.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
      fun p lo hi _ => rd.present p (FsRun.Records.input ⟨by omega,by omega⟩)
  have rtc : FsRun.RuntimeTables w c.cpu.external :=
    rth.frame (frHC.mono fun _ hp => low (FsRun.Records.input hp) hp.2)
  have sameAH : FsRun.SameChannels a.cpu.external h.cpu.external :=
    FsRun.TableBytes.channels (frAH.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
  have sameHC : FsRun.SameChannels h.cpu.external c.cpu.external :=
    FsRun.TableBytes.channels (frHC.mono fun _ hp =>
      low (FsRun.Records.input (FsRun.TableBytes.records hp)) (FsRun.TableBytes.records hp).2)
  have res0 := src.resources
  have start := BootLayout.resourceIssued res0.io res0.dma call
  have midR := BootLayout.resourcePidSpan hw start.1 start.2 pre
  obtain ⟨ioH,dmaH⟩ := SlotModel.Schedule.resourceKernel hw midR.1 midR.2 steps
  have lay : Frame SlotModel.DwordCompare.Write.layoutByte h.cpu.external c.cpu.external :=
    frHC.mono fun q hq => by
      have lo : 0x20d000 ≤ q.toNat ∧ q.toNat < 0x211d60 := by
        rcases hq with h1 | h1
        · unfold Window at h1; omega
        · unfold Direct.UserMap.layoutArea Window at h1; omega
      exact low (FsRun.Records.input ⟨lo.1,by omega⟩) (by omega)
  have ioC : SlotModel.DwordCompare.Write.Resources c.cpu.external :=
    ioH.keep lay fun q _ hq => backing q hq
  have dmaC : FlowCert.DmaBacked c.cpu.external := fun q hq => backing q (dmaH q hq)
  have pushFrame : Frame FsRun.Records y.ram x.ram := by
    rw [saved,SlotModel.SysTransition.pushed,fresh.spAt]
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro q hq lo hi
    change 0x123ff10 ≤ q.toNat at lo
    exact Nat.not_le_of_lt (Nat.lt_trans hq.2 (by decide)) lo
  have lowYC : Frame (fun q => 0x20d000 ≤ q.toNat ∧ q.toNat < 0x211d60) y.ram c.cpu.external :=
    ((pushFrame.mono fun _ hq => ⟨hq.1,by omega⟩).trans
      (mt.mem.mono fun _ hq => FsRun.Records.input ⟨hq.1,by omega⟩)).trans
      (frHC.mono fun _ hq => low (FsRun.Records.input ⟨hq.1,by omega⟩) (by omega))
  have words : ∀ t, t < 22 → WordAt c.cpu.external (Schedule.cell (procTF i) t)
      (SlotModel.SysTransition.trapWord (view a).regs t) := by
    intro t ht
    have tf := procTF_nat i
    have hi := i.isLt
    apply (fresh.words t ht).frame lowYC
    intro q hq
    have ck : (Schedule.cell (procTF i) t).toNat = (procTF i).toNat + 8*t :=
      addr_sum _ _ (by omega)
    rw [addr_sum _ _ (by omega)]
    omega
  have stateY : memLoad y.ram (SlotModel.SysTransition.stateCell i) 32 = 1 :=
    SlotModel.FsRecovery.SysClose.fresh_ready o fresh
  have stateC : memLoad (view c).ram (SlotModel.SysTransition.stateCell i) 32 = 1 := by
    have st := SlotModel.SysTransition.state_nat i
    have hi := i.isLt
    exact (lowYC.load ⟨by omega,by omega,fun _ lo hi' => ⟨by omega,by omega⟩⟩).trans stateY
  have bxH : (view h).regs[3] = y.regs[3] := by
    rw [mt.regs]
    exact bx
  have r15H : (view h).regs[15] = y.regs[15] := by
    rw [mt.regs]
    exact stride
  have rep : SlotModel.SysTransition.Reply i (view c) := by
    refine ⟨rel.pc.trans back.pc,?_,?_,?_⟩
    · rw [rel.regs]; exact back.sp
    · rw [rel.regs]; exact back.bx.trans (bxH.trans fresh.bx)
    · rw [rel.regs]; exact back.r15.trans (r15H.trans fresh.stride)
  have retY : memLoad x.ram 0x123ff48 64 = 0x2070b2 := by
    rw [saved,SlotModel.SysTransition.pushed,fresh.spAt]
    exact (read_past _ _ _ _ _ (by decide)).trans fresh.ret.read
  have top : memLoad (view c).ram 0x123ff48 64 = 0x2070b2 := by
    refine (frHC.load (n := 64) ⟨by decide,by decide,fun q lo hi' => ⟨SlotModel.SysTransition.retInside.2.2 q lo hi',
      stack_protected _ cap (by simp only [BitVec.reduceToNat] at lo; omega)
        (by simp only [BitVec.reduceToNat] at hi'; omega)⟩⟩).trans ?_
    exact (mt.mem.load (n := 64) SlotModel.SysTransition.retInside).trans retY
  have memH : UserRun.UserMemory h.cpu.external :=
    SlotModel.KernelChecked.memory steps ent.selected.ready rd kp ent.selected.memory
  have mxH : h.cpu.MXCSR = a.cpu.MXCSR :=
    hist.fold (fun _ z => z.cpu.MXCSR = a.cpu.MXCSR) rfl fun _ _ _ _ prev _ s => s.mxcsr.trans prev
  refine ⟨⟨k,a,pre,ent,?_,(UserRun.TableFrame.block steps).trans
      (SlotModel.HighCert.TrapSecure.tables secure),keepAC,kp.trans kept2,dk.trans data2,
      sameAH.trans sameHC,fun v => mxB (by rw [mxH]; exact v),words⟩,rep,top,stateC,
    post.toReady,kst,
    SlotModel.HighCert.TrapSecure.memory secure kept2 memH,
    SlotModel.HighCert.TrapSecure.priorBlock secure (ent.conditions.prior.block steps),
    rtc,ioC,dmaC⟩
  exact (hist.map fun _ _ _ _ _ s => .inl (.inr s)).trans body

theorem randomFinish
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (SysTransition.History.Step w e sig) k a l h)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h)
    (kp : SlotModel.Kept a h) (dk : SlotModel.DataKept a h)
    (fresh : Fresh i (view a) y)
    (hd : SysTransition.Handler y 33 0x200cae x) (mt : Matches x (view h))
    (body : Span e sig (RunGuardCold.Fresh.Tick w e sig b) l h l2 c)
    (secure : Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
      (RandomRun.UserWrite i) w e sig) l h l2 c)
    (mxB : FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR)
    (res : SlotModel.HighCert.TrapResult (fun _ => False) w e h
      (Direct.RandomRun.Answer i (view h)) c)
    (kc2 : Direct.SysTransition.kernelCode c.cpu.CS) :
    Replied w e sig b j i ip l2 c := by
  exact copyFinish src call pre ent hist rd kc kp dk fresh hd.mem
    (hd.keep 3 (by decide) (by decide)) (hd.keep 15 (by decide) (by decide))
    mt (toEntry fresh hd mt) body secure mxB res (fun _ out => ⟨out.toReturned,out.frame⟩) kc2

end Kernel.Proofs.Direct.SlotModel.RandomRow
