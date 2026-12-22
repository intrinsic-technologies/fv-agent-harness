import Kernel.Proofs.FamilyFilesFstatFill
import Kernel.Proofs.FamilyFilesRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.FsRun (Records RuntimeTables TableBytes)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (toEntry HistKept SegEnd)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.Assembly.Slice.FamilyFiles (FstatBad)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

structure FdContext (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (h : PlatformState) : Prop where
  ctx : CopyContext w e i h
  root : OutRoot i h
  tables : RuntimeTables w (view h).ram
  proc : (view h).regs[7] = Direct.ProcessRun.entryAddr i
  sp : (view h).regs[4] = 0x123ff18
  ret : memLoad (view h).ram 0x123ff18 64 = 0x200cae
  small : (view h).regs[6].toNat < 32
  slot : Fcntl.Valid (Fcntl.file (view h).ram i (view h).regs[6])

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c : PlatformState} {j k l t n nr : Nat} {i : Fin 16} {ip : Addr} {x y : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem OutRoot.after (root : OutRoot i h) (kept : Kept h c) : OutRoot i c := by
  intro zero v act
  rw [kept.root] at act
  exact root zero v act

theorem fdContext
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y nr 0x200cae x)
    (mt : Matches x (view h)) (rd : SlotModel.Ready w e h) (kp : Kept a h)
    (good : ¬ FstatBad (traceWith e sig b) j i) : FdContext w e i h := by
  have hw := ent.selected.ready.world
  have res := src.resources
  have start := BootLayout.resourceIssued res.io res.dma call
  have mid := BootLayout.resourcePidSpan hw start.1 start.2 pre
  have path := hist.map (Q := KernelChecked w e sig) fun _ _ _ _ _ hit => hit.1.kernel
  obtain ⟨io,dma⟩ := SlotModel.Schedule.resourceKernel hw mid.1 mid.2 path
  have first := toEntry fresh hd mt
  have before : Frame BootPT.area a.cpu.external h.cpu.external :=
    first.mono fun q hq => ⟨Direct.Inputs.tables hq,by
      have rg := hq
      unfold BootPT.area at rg
      unfold SysTransition.OutsideCall Kernel.Proofs.Direct.Schedule.OutsideTF Window
      rw [Kernel.Proofs.Direct.Schedule.procTF_nat]
      omega⟩
  have image := rd.image ent.selected.image before
  have rt : RuntimeTables w a.cpu.external :=
    res.tables.frame (ent.frame.mono fun _ hp => hp.input)
  have tabs : Frame TableBytes a.cpu.external h.cpu.external :=
    first.mono fun _ hp => ⟨hp.records.input,SlotModel.FsRecovery.SysClose.tables_outside hp i⟩
  have inv := rt.fields tabs fun p lo hi _ => rd.present p (Records.input ⟨by omega,by omega⟩)
  have sp : x.regs[4] = 0x123ff18 := (hd.keep 4 (by decide) (by decide)).trans fresh.spAt
  have word := hd.word
  rw [sp] at word
  have fd : (view h).regs[6] = regRdi (traceWith e sig b j).cpu := by
    rw [mt.regs]
    have arg : x.regs[6] = SysTransition.saved y 0x248 := (hd.args 0).2.1
    exact arg.trans (fresh.user _ ent.origin.regs).2.1
  have small : (regRdi (traceWith e sig b j).cpu).toNat < 32 :=
    Nat.lt_of_not_ge fun big => good (.inl big)
  refine ⟨⟨HighCert.Ready.ofImage rd image dma,io.data,image.slots i,io.slots i,rd.present⟩,
    ?_,inv,by rw [mt.regs]; exact (hd.keep 7 (by decide) (by decide)).trans fresh.proc,
    by rw [mt.regs]; exact sp,(mt.mem.load (by direct_bounds)).trans word,
    by rw [fd]; exact small,?_⟩
  · intro zero v act
    rw [kp.root,ent.selected.root,Kernel.Proofs.Direct.Schedule.active_slot] at act
    rw [← Option.some.inj act]
    exact zero
  · rw [fd]
    have eq : Fcntl.file (view h).ram i (regRdi (traceWith e sig b j).cpu) =
        Fcntl.file (traceWith e sig b j).cpu.external i (regRdi (traceWith e sig b j).cpu) := by
      have area := slot_inputs i _ small
      have out := slot_outside i _ small
      exact (mt.mem.load area).trans (by
        rw [hd.mem]
        exact (fresh.afterPush.frame.load out).trans (ent.frame.load area))
    rw [eq]
    exact Classical.byContradiction fun bad => good (.inr ⟨small,bad⟩)

theorem filesRestricted (seg : SegEnd w e sig b l h t c) (hw : valid w)
    (hm : restricted w h.cpu.external) : restricted w c.cpu.external :=
  seg.body.fold (fun _ z => restricted w z.cpu.external) hm fun _ _ _ _ prev _ hit =>
    prev.frame ((hit.park hw).1.1.step.frame.mono fun _ hp => .inr (.inr hp))

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
