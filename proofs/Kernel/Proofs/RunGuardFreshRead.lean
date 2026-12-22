import Kernel.Proofs.RunGuardFreshReadEntry
import Kernel.Proofs.RunGuardFreshAnswer
import Kernel.Proofs.BootContinuationRun

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry CodeCheck TameKc TameKcR
  ParkKeep)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {j n k l l2 : Nat} {i : Fin 16} {ip : Addr} {x y : View}

theorem fresh_untouched {q : Addr}
    (hq : q.toNat < 0x211d60 ∨ (0x62a980 ≤ q.toNat ∧ q.toNat < 0x1220000) ∨
      (0x123ff18 ≤ q.toNat ∧ q.toNat < 2^32)) :
    SlotModel.SysRead.untouched 0x123fee0 q := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> (try unfold Window) <;> (try simp only [BitVec.reduceToNat]) <;> omega

theorem keep_untouched {q : Addr} (hq : FreshKeep i q) :
    Inputs q ∧ SlotModel.SysRead.untouched 0x123fee0 q := by
  refine ⟨hq.1,fresh_untouched ?_⟩
  rcases hq.2.2 with low | drv | pt
  · exact .inl low
  · exact .inr (.inl ⟨by omega,by omega⟩)
  · unfold BootPT.area at pt
    exact .inr (.inr ⟨by omega,by omega⟩)

variable [Kernel.Proofs.NetworkConfig]

theorem freshFrame
    (res : SlotModel.HighCert.TrapResult (fun _ => False) w e h
      (SlotModel.SysRead.Post i 0x123fee0 0x200cae (view h)) c) :
    Frame (fun q => Inputs q ∧ SlotModel.SysRead.untouched 0x123fee0 q)
      h.cpu.external c.cpu.external :=
  SlotModel.SysTransition.readKeptFrame res

theorem readFinish
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h)
    (kp : SlotModel.Kept a h) (dk : SlotModel.DataKept a h)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y)
    (hd : SlotModel.SysTransition.Handler y 0 0x200cae x) (mt : Matches x (view h))
    (body : Span e sig (Tick w e sig b) l h l2 c)
    (secure : Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) w e sig) l h l2 c)
    (mxB : FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR)
    (res : SlotModel.HighCert.TrapResult (fun _ => False) w e h
      (SlotModel.SysRead.Post i 0x123fee0 0x200cae (view h)) c)
    (kc2 : Direct.SysTransition.kernelCode c.cpu.CS) :
    Replied w e sig b j i ip l2 c := by
  have hw := ent.selected.ready.world
  have o := ent.origin
  have frAH : Frame (fun q => Inputs q ∧ SlotModel.SysTransition.OutsideCall i q)
      a.cpu.external h.cpu.external := toEntry fresh hd mt
  have frHC := freshFrame res
  have entry := (SlotModel.SysRead.AtRead.handler fresh hd).transfer mt
  have kst := SlotModel.SysTransition.KernelState.ofTrapResult kc res kc2
  obtain ⟨post,_,kept2,data2,_,backing,z,out,rel,_⟩ := res
  have mem : Frame Inputs z.ram (view c).ram :=
    rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp
  have stk := SlotModel.SysRead.fresh_stack
  have keepAC : Frame (FreshKeep i) a.cpu.external c.cpu.external :=
    (frAH.mono fun _ hq => ⟨hq.1,hq.2.1⟩).trans (frHC.mono fun _ hq => keep_untouched hq)
  have steps : Span e sig (SlotModel.KernelChecked w e sig) k a l h :=
    hist.map fun _ _ _ _ _ s => s.1.kernel
  have rt : FsRun.RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => FsRun.Records.input hp)
  have rth : FsRun.RuntimeTables w h.cpu.external :=
    rt.fields (frAH.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
      fun p lo hi _ => rd.present p (FsRun.Records.input ⟨by omega,by omega⟩)
  have rtc : FsRun.RuntimeTables w c.cpu.external :=
    (out.tables stk rth).frame (mem.mono fun _ hp => FsRun.Records.input hp)
  have sameAH : FsRun.SameChannels a.cpu.external h.cpu.external :=
    FsRun.TableBytes.channels (frAH.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
  have sameHC : FsRun.SameChannels h.cpu.external c.cpu.external :=
    (out.channels stk).trans (FsRun.TableBytes.channels
      (mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)))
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
      exact ⟨FsRun.Records.input ⟨lo.1,by omega⟩,fresh_untouched (.inl lo.2)⟩
  have ioC : SlotModel.DwordCompare.Write.Resources c.cpu.external :=
    ioH.keep lay fun q _ hq => backing q hq
  have dmaC : FlowCert.DmaBacked c.cpu.external := fun q hq => backing q (dmaH q hq)
  have pushFrame : Frame FsRun.Records y.ram x.ram := by
    rw [hd.mem,SlotModel.SysTransition.pushed,fresh.spAt]
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro q hq lo hi
    change 0x123ff10 ≤ q.toNat at lo
    exact Nat.not_le_of_lt (Nat.lt_trans hq.2 (by decide)) lo
  have lowYC : Frame (fun q => 0x20d000 ≤ q.toNat ∧ q.toNat < 0x211d60) y.ram c.cpu.external :=
    ((pushFrame.mono fun _ hq => ⟨hq.1,by omega⟩).trans
      (mt.mem.mono fun _ hq => FsRun.Records.input ⟨hq.1,by omega⟩)).trans
      (frHC.mono fun _ hq => ⟨FsRun.Records.input ⟨hq.1,by omega⟩,fresh_untouched (.inl hq.2)⟩)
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
  have back := out.back
  have rep : SlotModel.SysTransition.Reply i (view c) := by
    refine ⟨rel.pc.trans back.pc,?_,?_,?_⟩
    · rw [rel.regs]; exact back.sp
    · rw [rel.regs]; exact back.bx.trans entry.bx
    · rw [rel.regs]; exact back.r15.trans entry.stride
  have top : memLoad (view c).ram 0x123ff48 64 = 0x2070b2 :=
    (frHC.load ⟨by decide,by decide,fun q lo hi' => ⟨(Or.inl (Or.inr (Or.inl ⟨by
        simp only [BitVec.reduceToNat] at lo hi'; omega,by
        simp only [BitVec.reduceToNat] at lo hi'; omega⟩)) : Inputs q),fresh_untouched (.inr (.inr ⟨by
        simp only [BitVec.reduceToNat] at lo; omega,by
        simp only [BitVec.reduceToNat] at hi'; omega⟩))⟩⟩).trans entry.ret
  have memH : UserRun.UserMemory h.cpu.external :=
    SlotModel.KernelChecked.memory steps ent.selected.ready rd kp ent.selected.memory
  have mxH : h.cpu.MXCSR = a.cpu.MXCSR :=
    hist.fold (fun _ z => z.cpu.MXCSR = a.cpu.MXCSR) rfl fun _ _ _ _ prev _ s => s.1.mxcsr.trans prev
  refine ⟨⟨k,a,pre,ent,?_,(UserRun.TableFrame.block steps).trans
      (SlotModel.HighCert.TrapSecure.tables secure),keepAC,kp.trans kept2,dk.trans data2,
      sameAH.trans sameHC,fun v => mxB (by rw [mxH]; exact v),words⟩,rep,top,stateC,
    post.toReady,kst,
    SlotModel.HighCert.TrapSecure.memory secure kept2 memH,
    SlotModel.HighCert.TrapSecure.priorBlock secure (ent.conditions.prior.block steps),
    rtc,ioC,dmaC⟩
  exact (hist.map fun _ _ _ _ _ s => .inr (.inl s)).trans body

end Kernel.Proofs.Direct.RunGuardCold.Fresh
