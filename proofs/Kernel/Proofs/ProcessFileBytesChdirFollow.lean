import Kernel.Proofs.ProcessFileBytesChdirRelease
import Kernel.Proofs.ProcessFileBytesSurvivors
import Kernel.Proofs.ProcessOutsideCwdBody
import Kernel.Proofs.ProcessOutRenameBytesPool
import Kernel.Proofs.FamilyExecCommitSize

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes.Chdir
open ProcessOutside.Cwd.Change (Proof lower)
open Kernel.Proofs.KernelObjects.Ramfs (inoSize inodeAddr_bounds fieldAddr_toNat)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr fieldAddr)
open RunGuardCold.Fresh (HistKept SegEnd EndAt EndAtCwd)
open SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open SlotModel.ProcessRun (ChdirCall ChdirBack ChdirReturned chdirStoreRam)
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoId inoRefs inoNlink)
open SlotModel.FsRun.Paths
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c : PlatformState} {j k l l1 l2 n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

def Step : Check := fun _ a _ _ => a.cpu.CPL = 0

def Tick (u : ProcessView.Files.Inode) : Check :=
  fun _ a c _ => Frame (Region u) a.cpu.external c.cpu.external

def All (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (a : PlatformState)
    (l : Nat) (c : PlatformState) : Prop :=
  ∀ u, Span e sig (Tick u) k a l c

def End (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i : Fin 16) (l : Nat) (h : PlatformState) : Resume.Post :=
  fun t c => ProcessOutside.Cwd.Change.End w e sig b i l h t c ∧
    ∀ u, 0 < ProcessView.Files.size c.cpu.external u → Span e sig (Tick u) l h t c

theorem follow (base : PlatformState) (handler : SlotModel.KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : SlotModel.KernelState a) {Q : View → Prop}
    (mt : Matches x (view a)) {o : Nat}
    (proof : Proof (mask o) n x Q) :
    Resume.PlanCost e sig Step n k a (fun t c =>
      Span e sig (SlotModel.KernelChecked w e sig) k a t c ∧ SegEnd w e sig base k a t c ∧
      (∀ u : ProcessView.Files.Inode, u.val ≠ o → Span e sig (Tick u) k a t c) ∧
      ∃ z, Q z ∧ Matches z (view c)) := by
  let keep := fun p => HistKept p ∨ ProcessOutside.Release.Stable (mask o) p
  have input : ∀ p, keep p → Inputs p := fun p hp =>
    hp.elim (SlotModel.SysTransition.History.protectedInput p) ProcessOutside.Release.Stable.input
  have cert : Registry.PC.Avoid.Cert keep n x Q :=
    SlotModel.FsRun.Fcntl.Quiet.sites (fun _ _ site =>
      ⟨⟨site.1.original,site.1.mxcsr⟩,site.1.skip⟩)
      (proof.mono fun _ hp => hp.elim (fun log => .inl (.inl (.inl log))) Or.inr)
  have path := Registry.PC.Avoid.follow (i := k) input handler rd kc cert mt
  apply (path.history.map (Q := Step) fun _ _ _ _ _ hit => hit.1.kernel.priv.1).weaken
  rintro t c ⟨span,_,post,seg,kp,dk,_,result⟩
  have hist := span.map (Q := Registry.PC.Avoid.Step HistKept w e sig) fun _ _ _ _ _ hit =>
    ⟨hit.1.mono (fun _ hp => .inl hp),hit.2⟩
  refine ⟨hist.map fun _ _ _ _ _ hit => hit.1.kernel,
    SegEnd.ofHistory hist rd post seg kp dk,?_,result⟩
  intro u ne
  exact span.map fun _ _ _ _ _ hit => region u ne
    (hit.1.frame.mono fun _ => Or.inr)
    ((SlotModel.ClockRow.checkedOutside hit.1.kernel).mono fun _ hp => ProcessFiles.poolOutside rd.world hp)

theorem failPath (he : EnvValid c6iMetalLayout e) (seg : SegEnd w e sig b l h l2 c)
    {yP : View} (mtP : Matches yP (view c)) (prior : All e sig l h l2 c)
    (fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) (view h).ram yP.ram)
    (r15 : yP.regs[15] = (view h).regs[15])
    (cert : ProcessOutside.Save.Safe.Proof n yP (fun z => ∃ u,
      ChdirReturned (view h).regs u z ∧ u.regs[0] ≠ 0x4000000000000000 ∧
      u.ram = yP.ram ∧ u.regs[15] = yP.regs[15])) :
    ∃ m, Resume.PlanCost e sig Step m l2 c (End w e sig b i l h) := by
  refine ⟨n,(follow (k := l2) b (SlotModel.kernelHandler he) seg.ready seg.kernel mtP
    (lower (mask 256) cert)).weaken ?_⟩
  rintro l3 d ⟨_,seg3,kept,z,⟨u,ret,nb,uram,u15⟩,mtz⟩
  have res : PathResult (view h).regs (view h).ram z :=
    ⟨ret.pc,ret.sp,ret.bx,(ret.keep 15 (by decide) (by decide)).trans (u15.trans r15),
      by rw [ret.keep 0 (by decide) (by decide)]; exact nb,
      by rw [ret.ram,uram]; exact PathEffect.scratch fr⟩
  have out := res.actual mtz
  exact ⟨⟨.inl (out.endAt (seg.trans seg3)),out.value⟩,
    fun u _ => (prior u).trans (kept u (Nat.ne_of_lt u.isLt))⟩

theorem successPath (he : EnvValid c6iMetalLayout e) (seg : SegEnd w e sig b l h l2 c)
    {yP : View} (mtP : Matches yP (view c)) (prior : All e sig l h l2 c) {R : Ram} (eff : ChdirEffect i (view h).ram R)
    {o : Nat} (drop : o = 256 ∨ inoSize R o = 0)
    (r15 : yP.regs[15] = (view h).regs[15])
    (cert : Proof (mask o) n yP (fun z => ∃ u,
      ChdirReturned (view h).regs u z ∧ u.regs[0] = 0 ∧ u.ram = R ∧
      u.regs[15] = yP.regs[15])) :
    ∃ m, Resume.PlanCost e sig Step m l2 c (End w e sig b i l h) := by
  refine ⟨n,(follow (k := l2) b (SlotModel.kernelHandler he) seg.ready seg.kernel mtP cert).weaken ?_⟩
  rintro l3 d ⟨_,seg3,kept,z,⟨u,ret,u0,uram,u15⟩,mtz⟩
  have s := seg.trans seg3
  have zram : z.ram = R := ret.ram.trans uram
  have mz : Frame Inputs R (view d).ram := by
    rw [← zram]
    exact mtz.mem
  have cr (t : Nat) (ht : t < 32) : (view d).regs[t] = z.regs[t] := by rw [mtz.regs]
  have rd724 := Kernel.Proofs.Direct.ProcessRun.field_workspace i (off := 724) (n := 4) (by decide)
  have g : Inside Inputs (fieldAddr i 724) 4 :=
    ⟨rd724.1,rd724.2.1,fun q lo hi => (Or.inl (rd724.2.2 q lo hi) : Inputs q)⟩
  have cwdEq : memLoad d.cpu.external (fieldAddr i 724) 32 = memLoad R (fieldAddr i 724) 32 :=
    mz.load (n := 32) g
  refine ⟨⟨.inr ⟨s.body,s.ready,s.kernel,s.kept,s.data,s.backing,s.tables,s.memory,s.prior,s.mx,
    mtz.pc.trans ret.pc,(cr 4 (by decide)).trans ret.sp,(cr 3 (by decide)).trans ret.bx,
    (cr 15 (by decide)).trans ((ret.keep 15 (by decide) (by decide)).trans (u15.trans r15)),
    eff.keep.trans (mz.mono fun _ hq => hq.1),
    fun rt => (eff.tables rt).frame (mz.mono fun _ hp => FsRun.Records.input hp),
    FsRun.SameChannels.of_files (eff.files.trans
      (mz.mono fun _ hp => FsRun.Records.input (FsRun.records_of_files hp))),
    by rw [cwdEq]; exact eff.cwd⟩,?_⟩,?_⟩
  · rw [cr 0 (by decide),ret.keep 0 (by decide) (by decide),u0]
    decide
  intro v live
  refine (prior v).trans (kept v ?_)
  intro same
  rcases drop with root | zero
  · exact (Nat.ne_of_lt v.isLt) (same.trans root)
  have bound := inodeAddr_bounds v.isLt
  have off : (inodeAddr v.val + 8).toNat = (inodeAddr v.val).toNat + 8 :=
    fieldAddr_toNat v.isLt (c := 8) (by decide)
  have eq : inoSize d.cpu.external v.val = inoSize R v.val :=
    mz.load (a := inodeAddr v.val + 8) (n := 64) ⟨by omega,by omega,fun _ _ _ => .inl (.inl (by omega))⟩
  rw [ProcessFiles.size_read,eq,same,zero] at live
  exact (by decide : ¬ 0 < (0#64).toNat) live

end Kernel.Proofs.Direct.ProcessFileBytes.Chdir
