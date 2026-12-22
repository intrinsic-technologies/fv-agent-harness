import Kernel.Proofs.RunGuardFreshKeepCwd
import Kernel.Proofs.RunGuardFreshWide
import Kernel.Proofs.RunGuardFreshTyped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here Commons)
open Assembly.Slice (CheckedTick LaterUser PeerState)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry ScheduledAnswer AnswerAt
  AnswerWords GuardBytes)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {B : Check} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {j n k l l2 cost : Nat} {i : Fin 16} {ip : Addr} {x y : View}

structure RepliedCwd (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) (l : Nat) (c : PlatformState) : Prop where
  route : ∃ k a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
    AtDispatchEntry w e sig b j i ip k a ∧ Span e sig (Tick w e sig b) k a l c ∧
    UserRun.TableFrame a c ∧ Frame (FreshKeepCwd i) a.cpu.external c.cpu.external ∧
    SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
    FsRun.SameChannels a.cpu.external c.cpu.external ∧
    (FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR) ∧
    ∀ k, k < 22 → WordAt c.cpu.external (Schedule.cell (procTF i) k)
      (SlotModel.SysTransition.trapWord (view a).regs k)
  reply : SlotModel.SysTransition.Reply i (view c)
  top : memLoad (view c).ram 0x123ff48 64 = 0x2070b2
  state : memLoad (view c).ram (SlotModel.SysTransition.stateCell i) 32 = 1
  ready : SlotModel.Ready w e c
  kernel : SlotModel.KernelState c
  memory : UserRun.UserMemory c.cpu.external
  prior : UserRun.Prior sig l c
  tables : FsRun.RuntimeTables w c.cpu.external
  io : SlotModel.DwordCompare.Write.Resources c.cpu.external
  dma : FlowCert.DmaBacked c.cpu.external
  cwd : (memLoad c.cpu.external (ProcessRun.fieldAddr i 724) 32).toNat < 256

structure EndAtCwd (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (l : Nat) (h : PlatformState) (l2 : Nat) (c : PlatformState) : Prop where
  body : Span e sig (Tick w e sig b) l h l2 c
  ready : SlotModel.Ready w e c
  kernel : SlotModel.KernelState c
  kept : SlotModel.Kept h c
  data : SlotModel.DataKept h c
  backing : Direct.HighCert.Backing h.cpu.external c.cpu.external
  tables : UserRun.TableFrame h c
  memory : UserRun.UserMemory h.cpu.external → UserRun.UserMemory c.cpu.external
  prior : UserRun.Prior sig l h → UserRun.Prior sig l2 c
  mx : FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR
  pc : (view c).pc = 0x200cae
  sp : (view c).regs[4] = 0x123ff20
  bx : (view c).regs[3] = (view h).regs[3]
  r15 : (view c).regs[15] = (view h).regs[15]
  keep : Frame (fun q => Inputs q ∧ BodyKeep q ∧ ¬ CallerPrivateCwd i q) h.cpu.external c.cpu.external
  files : FsRun.RuntimeTables w h.cpu.external → FsRun.RuntimeTables w c.cpu.external
  same : FsRun.SameChannels h.cpu.external c.cpu.external
  cwd : (memLoad c.cpu.external (ProcessRun.fieldAddr i 724) 32).toNat < 256

theorem finishAtCwd {nr : Nat}
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (rd : SlotModel.Ready w e h)
    (kp : SlotModel.Kept a h) (dk : SlotModel.DataKept a h)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y)
    (hd : SlotModel.SysTransition.Handler y nr 0x200cae x) (mt : Matches x (view h))
    (en : EndAtCwd w e sig b i l h l2 c) :
    RepliedCwd w e sig b j i ip l2 c := by
  have hw := ent.selected.ready.world
  have o := ent.origin
  have frAH : Frame (fun q => Inputs q ∧ SlotModel.SysTransition.OutsideCall i q)
      a.cpu.external h.cpu.external := toEntry fresh hd mt
  have backing := en.backing
  have frHC : Frame (fun q => Inputs q ∧ BodyKeep q ∧ ¬ CallerPrivateCwd i q)
      h.cpu.external c.cpu.external := en.keep
  have keepAC : Frame (FreshKeepCwd i) a.cpu.external c.cpu.external :=
    (frAH.mono fun _ hq => ⟨hq.1.1,hq.1.2.1⟩).trans (frHC.mono fun _ hq => ⟨hq.1.1,by
      rcases hq.1.2.2 with low | drv | pt
      · exact .inl low
      · exact .inr (.inl drv)
      · exact .inr (.inr (.inl pt)),hq.2⟩)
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
    en.files rth
  have sameAH : FsRun.SameChannels a.cpu.external h.cpu.external :=
    FsRun.TableBytes.channels (frAH.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
  have res0 := src.resources
  have start := BootLayout.resourceIssued res0.io res0.dma call
  have midR := BootLayout.resourcePidSpan hw start.1 start.2 pre
  obtain ⟨ioH,dmaH⟩ := SlotModel.Schedule.resourceKernel hw midR.1 midR.2 steps
  have lay : Frame SlotModel.DwordCompare.Write.layoutByte h.cpu.external c.cpu.external :=
    frHC.mono fun q hq => by
      have lo : 0x20d000 ≤ q.toNat ∧ q.toNat < 0x20d210 := by
        rcases hq with h1 | h1
        · unfold Window at h1; omega
        · unfold Direct.UserMap.layoutArea Window at h1; omega
      have := i.isLt
      exact ⟨FsRun.Records.input ⟨lo.1,by omega⟩,.inl (by omega),by unfold CallerPrivateCwd CallerPrivate Window; omega⟩
  have ioC : SlotModel.DwordCompare.Write.Resources c.cpu.external :=
    ioH.keep lay fun q _ hq => backing q hq
  have dmaC : FlowCert.DmaBacked c.cpu.external := fun q hq => backing q (dmaH q hq)
  have pushFrame : Frame FsRun.Records y.ram x.ram := by
    rw [hd.mem,SlotModel.SysTransition.pushed,fresh.spAt]
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro q hq lo hi
    change 0x123ff10 ≤ q.toNat at lo
    exact Nat.not_le_of_lt (Nat.lt_trans hq.2 (by decide)) lo
  have lowYC : Frame (fun q => (0x20d000 ≤ q.toNat ∧ q.toNat < 0x211d60) ∧ ¬ CallerPrivateCwd i q)
      y.ram c.cpu.external :=
    ((pushFrame.mono fun _ hq => ⟨hq.1.1,by have := hq.1.2; omega⟩).trans
      (mt.mem.mono fun _ hq => FsRun.Records.input ⟨hq.1.1,by have := hq.1.2; omega⟩)).trans
      (frHC.mono fun _ hq => ⟨FsRun.Records.input ⟨hq.1.1,by have := hq.1.2; omega⟩,.inl hq.1.2,hq.2⟩)
  have words : ∀ t, t < 22 → WordAt c.cpu.external (Schedule.cell (procTF i) t)
      (SlotModel.SysTransition.trapWord (view a).regs t) := by
    intro t ht
    have tf := procTF_nat i
    have hi := i.isLt
    apply (fresh.words t ht).frame lowYC
    intro q hq
    have ck : (Schedule.cell (procTF i) t).toNat = (procTF i).toNat + 8*t :=
      addr_sum _ _ (by omega)
    unfold CallerPrivateCwd CallerPrivate Window
    rw [addr_sum _ _ (by omega)]
    omega
  have stateY : memLoad y.ram (SlotModel.SysTransition.stateCell i) 32 = 1 :=
    SlotModel.FsRecovery.SysClose.fresh_ready o fresh
  have stateC : memLoad (view c).ram (SlotModel.SysTransition.stateCell i) 32 = 1 := by
    have st := SlotModel.SysTransition.state_nat i
    have hi := i.isLt
    exact (lowYC.load ⟨by omega,by omega,fun _ lo hi' => ⟨⟨by omega,by omega⟩,by
      unfold CallerPrivateCwd CallerPrivate Window; omega⟩⟩).trans stateY
  have rep : SlotModel.SysTransition.Reply i (view c) := by
    refine ⟨en.pc,en.sp,?_,?_⟩
    · rw [en.bx,mt.regs,hd.keep 3 (by decide) (by decide)]; exact fresh.bx
    · rw [en.r15,mt.regs,hd.keep 15 (by decide) (by decide)]; exact fresh.stride
  have topH : memLoad (view h).ram 0x123ff48 64 = 0x2070b2 := by
    have s1 : memLoad (view h).ram 0x123ff48 64 = memLoad x.ram 0x123ff48 64 :=
      mt.mem.load (by direct_bounds)
    rw [s1,hd.mem,SlotModel.SysTransition.pushed]
    refine (read_past _ _ _ _ _ ?_).trans fresh.ret.read
    rw [fresh.spAt]; decide
  have top : memLoad (view c).ram 0x123ff48 64 = 0x2070b2 :=
    (frHC.load ⟨by decide,by decide,fun q lo hi' => ⟨(Or.inl (Or.inr (Or.inl ⟨by
        simp only [BitVec.reduceToNat] at lo hi'; omega,by
        simp only [BitVec.reduceToNat] at lo hi'; omega⟩)) : Inputs q),.inr (.inr (.inr ⟨by
        simp only [BitVec.reduceToNat] at lo; omega,by
        simp only [BitVec.reduceToNat] at hi'; omega⟩)),by
        have := i.isLt
        unfold CallerPrivateCwd CallerPrivate Window
        simp only [BitVec.reduceToNat] at lo
        omega⟩⟩).trans topH
  have memH : UserRun.UserMemory h.cpu.external :=
    SlotModel.KernelChecked.memory steps ent.selected.ready rd kp ent.selected.memory
  have mxH : h.cpu.MXCSR = a.cpu.MXCSR :=
    hist.fold (fun _ z => z.cpu.MXCSR = a.cpu.MXCSR) rfl fun _ _ _ _ prev _ s => s.1.mxcsr.trans prev
  refine ⟨⟨k,a,pre,ent,?_,(UserRun.TableFrame.block steps).trans
      en.tables,keepAC,kp.trans en.kept,dk.trans en.data,
      sameAH.trans en.same,fun v => en.mx (by rw [mxH]; exact v),words⟩,rep,top,stateC,
    en.ready,en.kernel,en.memory memH,en.prior (ent.conditions.prior.block steps),
    rtc,ioC,dmaC,en.cwd⟩
  exact (hist.map fun _ _ _ _ _ s => .inr (.inl s)).trans en.body

end Kernel.Proofs.Direct.RunGuardCold.Fresh
