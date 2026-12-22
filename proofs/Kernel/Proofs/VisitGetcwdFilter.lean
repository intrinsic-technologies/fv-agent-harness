import Kernel.Proofs.RunGuardPhysicalReapTables
import Kernel.Proofs.VisitGetcwdPhysical
import Kernel.Proofs.VisitWriteFreshAnswer

namespace Kernel.Proofs.Direct.SlotModel.VisitGetcwd
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh
open Kernel.Proofs.Direct.RunGuardCold.ReapTables (filterInput)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  (AllowedEntry CopyContext ResolveInputs resolveInputs allowedEntry)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall PidStep)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (GetcwdCopyAt copiedAt GetcwdCopied lenNat)
open Kernel.Proofs.Direct.ProcessRun (entryAddr fieldAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {j k l t n : Nat} {i : Fin 16} {ip np : Addr}
  {x y : View} {Q : View → Prop}

theorem filterCert (proof : SysTransition.Driver.Framed.Safe.Proof n x Q) :
    SysTransition.Driver.Framed.Safe.Proof n x (fun y =>
      Q y ∧ Frame (Window 0x62a9c0 22) x.ram y.ram) := by
  induction proof with
  | done out => exact .done ⟨out,.refl _⟩
  | issue site pc guard safe _ ih =>
    refine .issue site pc guard safe fun q => (ih q).weaken fun _ out => ⟨out.1,?_⟩
    exact ((SysTransition.journalFrame _ (safe q).2).mono fun _ hp =>
      .inr (.inr (.inr (.inr (.inr (.inr hp)))))).trans out.2

variable [Kernel.Proofs.NetworkConfig]

theorem walkFilter (base : PlatformState) (he : EnvValid c6iMetalLayout e)
    (rd : Ready w e h) (kc : KernelState h)
    (pc : (view h).pc = 0x204e80) (proc : (view h).regs[7] = entryAddr i)
    (sp : (view h).regs[4] = 0x123ff18) (ret : memLoad (view h).ram 0x123ff18 64 = 0x200cae)
    (setup : memLoad (view h).ram (fieldAddr i 708) 32 ≠ 0 → AllowedEntry i (view h) ∧
      ∀ p, p < 256 → (KernelObjects.Ramfs.inoParent (view h).ram p).toNat < 256) :
    ∃ m, Resume.PlanCost e sig (BodyTick w e sig base i) m l h (fun k a =>
      SegEnd w e sig base l h k a ∧ Frame (Window 0x62a9c0 22) h.cpu.external a.cpu.external ∧
      Stage i (view h) (view a)) := by
  obtain ⟨n,p⟩ := first pc proc sp ret setup
  refine (RunGuardCold.Cost.bindVariable (S := fun k a =>
    SegEnd w e sig base l h k a ∧ Frame (Window 0x62a9c0 22) h.cpu.external a.cpu.external ∧
      Stage i (view h) (view a))
    (follow (k := l) (sig := sig) base i he rd kc (filterCert p) (.refl _)) ?_).elim
      fun _ plan => ⟨_,plan⟩
  rintro u c ⟨seg,z,⟨⟨m,cert⟩,firstFrame⟩,mz⟩
  refine ⟨m,(follow (k := u) base i he seg.ready seg.kernel (filterCert cert) mz).weaken ?_⟩
  rintro t d ⟨tail,v,⟨out,lastFrame⟩,mt⟩
  exact ⟨seg.trans tail,(firstFrame.trans lastFrame).trans
    (mt.mem.mono fun _ hp => filterInput hp),out _ mt⟩

theorem copyReturnFilter (he : EnvValid c6iMetalLayout e)
    (seg : SegEnd w e sig b l h k a) (ctx : CopyContext w e i a) (slot : i ≠ 0)
    (hm : restricted w a.cpu.external) (back : UserRun.TrapBacked a.cpu.external)
    (fr : Frame KeepRec (view h).ram (view a).ram)
    (copy : GetcwdCopyAt (view h).regs np (view a)) (proc : (view h).regs[7] = entryAddr i) :
    ∃ m, Resume.PlanCost e sig (BodyTick w e sig b i) m k a (fun t c =>
      (EndAt w e sig b l h t c ∧ Result (view c).regs[0]) ∧
      Frame (Window 0x62a9c0 22) a.cpu.external c.cpu.external) := by
  obtain ⟨m,path⟩ := copySegment (k := k) (sig := sig) b he ctx seg.kernel slot hm back copy proc
  refine ⟨m+(3+8),path.bind ?_⟩
  rintro t c ⟨second,z,rz,memz,pcz,regsz⟩
  let z' : View := ⟨z.pc,z.regs,(view c).flags,z.ram⟩
  have cp := copiedAt copy rz
  have cp' : GetcwdCopied (view h).regs (0x100 - np) z.regs[0] z' :=
    ⟨cp.pc,cp.sp,cp.value,cp.len,cp.saves⟩
  have mtz : Matches z' (view c) := ⟨pcz,regsz,rfl,memz⟩
  have keep : Frame KeepRec (view h).ram z'.ram := fr.trans (rz.frame.mono fun _ hq => copyKeep hq)
  have config : Frame (Window 0x62a9c0 22) a.cpu.external z'.ram := by
    refine rz.frame.mono ?_
    intro p hp
    unfold Window at hp
    refine ⟨?_,fun dest => ?_⟩
    · unfold Direct.UserCopy.Bulk.scratch Window
      rw [show ((0x123fe60 : Addr) - 16).toNat = 0x123fe50 from rfl]
      omega
    · have inSlot : (c6iMetalLayout.slotRange i).contains p := by
        simpa [Direct.UserCopy.Bulk.dest] using dest
      have := Direct.UserCopy.Bulk.slot_high inSlot
      omega
  refine (follow (k := t) b i he second.ready second.kernel (Framed.getcwdCopiedReturn cp') mtz).weaken ?_
  rintro u d ⟨third,v,⟨_,ans,unwind⟩,mt⟩
  refine ⟨Back.finish ((seg.trans second).trans third)
    ((fromUnwind (x := view h) unwind ?_ ?_).transfer mt),?_⟩
  · rw [ans.ram]
    exact keep
  · rw [ans.value]
    exact copyAnswerRax _ _ (by rw [lenNat np copy.bound]; omega)
  · refine Frame.trans ?_ (mt.mem.mono fun _ hp => filterInput hp)
    rw [unwind.ram,ans.ram]
    exact config

theorem bodyFilter (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (rd : Ready w e h) (kc : KernelState h) (kp : Kept a h)
    (hm : restricted w h.cpu.external) (fresh : SysTransition.Fresh i (view a) y)
    (hd : SysTransition.Handler y 17 0x200cae x) (mt : Matches x (view h)) :
    ∃ m, Resume.PlanCost e sig (BodyTick w e sig b i) m l h (fun t c =>
      (EndAt w e sig b l h t c ∧ Result (view c).regs[0]) ∧
      Frame (Window 0x62a9c0 22) h.cpu.external c.cpu.external) := by
  have info (cap : memLoad (view h).ram (fieldAddr i 708) 32 ≠ 0) :
      AllowedEntry i (view h) ∧ ResolveInputs w e i h := by
    have inp := ProcessRun.proc_input i (off := 708) (n := 4) (by decide)
    have eq : memLoad (view h).ram (fieldAddr i 708) 32 =
        (Direct.ProcessRun.field (traceWith e sig b j) i Direct.ProcessRun.lm.procFsCapOff).toBitVec := by
      rw [mt.mem.load (n := 32) inp,hd.mem,
        fresh.afterPush.frame.load (n := 32) (ProcessRun.call_outside_field i (off := 708) (by decide) (by decide))]
      exact (ent.frame.load inp).trans (Direct.ProcessRun.field_load _ i (off := 708) (by decide))
    have allow := allowedEntry src ent fresh hd mt (fun z => cap (eq.trans (congrArg UInt32.toBitVec z)))
    exact ⟨allow,resolveInputs src call pre ent hist fresh hd mt allow (.zero _ _) (.refl _) rd⟩
  have pc : (view h).pc = 0x204e80 := mt.pc.trans hd.pc
  have proc : (view h).regs[7] = entryAddr i := by
    rw [mt.regs]
    exact (hd.keep 7 (by decide) (by decide)).trans fresh.proc
  have sp : x.regs[4] = 0x123ff18 := (hd.keep 4 (by decide) (by decide)).trans fresh.spAt
  have ret := hd.word
  rw [sp] at ret
  obtain ⟨n,path⟩ := walkFilter (sig := sig) (l := l) b call.env rd kc pc proc (by rw [mt.regs,sp])
    ((mt.mem.load (by direct_bounds)).trans ret) (fun cap => ⟨(info cap).1,(info cap).2.parents⟩)
  refine (RunGuardCold.Cost.bindVariable (S := fun t c =>
    (EndAt w e sig b l h t c ∧ Result (view c).regs[0]) ∧
    Frame (Window 0x62a9c0 22) h.cpu.external c.cpu.external)
    path ?_).elim fun _ p => ⟨_,p⟩
  rintro t c ⟨seg,walkFrame,out⟩
  rcases out with done | ⟨cap,fr,np,copy⟩
  · exact ⟨0,.here ⟨Back.finish seg done,walkFrame⟩⟩
  have hm' := seg.body.fold (fun _ z => restricted w z.cpu.external) hm
    fun _ _ _ _ prev _ hit => prev.frame ((hit.park rd.world).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
  have mem := KernelChecked.memory (hist.map fun _ _ _ _ _ s => s.1.kernel)
    ent.selected.ready rd kp ent.selected.memory
  obtain ⟨allowed,inputs⟩ := info cap
  obtain ⟨m,tail⟩ := copyReturnFilter call.env seg (copyContext inputs.context seg fr) allowed.slot hm'
    (seg.memory mem).trap fr copy proc
  exact ⟨m,tail.weaken fun out => ⟨out.1,walkFrame.trans out.2⟩⟩

end Kernel.Proofs.Direct.SlotModel.VisitGetcwd
