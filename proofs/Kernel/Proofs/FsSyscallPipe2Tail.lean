import Kernel.Proofs.FsSyscallPipe2Epi

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c0 : PlatformState} {l l0 : Nat} {i : Fin 16} {U : Fin 4 → Prop} {x u ys : View}

def SavedArea (p : Addr) : Prop := 0x123fee8 ≤ p.toNat ∧ p.toNat < 0x123ff20

theorem saved_stack (m : Ram) (s : Addr) {k : Nat} (v : BitVec k) (_lo : 0x1000000 ≤ s.toNat)
    (hi : s.toNat + k/8 ≤ 0x123fee8) : Frame SavedArea m (memStore m s v) :=
  Frame.afterWrite _ _ _ (.refl _) (by omega) fun p hp l u => by unfold SavedArea at hp; omega

theorem saved_alloc {m0 : Ram} {q j1 j2 : Nat} (hq : q < 16) (h1 : j1 < 128) (h2 : j2 < 128) :
    Frame SavedArea m0 (SlotModel.FsRun.Pipe2.allocRam m0 q j1 j2) := by
  have f0 : Frame SavedArea m0 (SlotModel.FsRun.Pipe2.hdrRam m0 q) :=
    (SlotModel.FsRun.Pipe2.header_frame (m := m0) hq).mono fun _ hp w => by
      unfold SavedArea at hp
      unfold Window at w
      omega
  have f1 : Frame SavedArea (SlotModel.FsRun.Pipe2.hdrRam m0 q)
      (FsRun.writeEnd (SlotModel.FsRun.Pipe2.hdrRam m0 q) (Transport.openFileAddr FsRun.lm j1) q false) :=
    (SlotModel.FsRun.Pipe2.row_frame h1 false).mono fun _ hp w => by
      unfold SavedArea at hp
      unfold Window at w
      omega
  have f2 : Frame SavedArea (SlotModel.FsRun.Pipe2.midRam m0 q j1)
      (FsRun.writeEnd (SlotModel.FsRun.Pipe2.midRam m0 q j1) (Transport.openFileAddr FsRun.lm j2) q true) :=
    (SlotModel.FsRun.Pipe2.row_frame h2 true).mono fun _ hp w => by
      unfold SavedArea at hp
      unfold Window at w
      omega
  unfold SlotModel.FsRun.Pipe2.allocRam
  refine (((f0.trans f1).trans ?_).trans f2).trans (saved_stack _ _ _ (by decide) (by decide))
  unfold SlotModel.FsRun.Pipe2.midRam
  exact saved_stack _ _ _ (by decide) (by decide)

theorem saved_installed {a : Ram} {f0 f1 : Nat} (A0 A1 : BitVec 16) (F0 F1 : BitVec 8)
    (hf0 : f0 < 32) (hf1 : f1 < 32) :
    Frame SavedArea a (SlotModel.FsRun.Pipe2.installed a i f0 f1 A0 A1 F0 F1) := by
  have s0 := SlotModel.FsRun.Fcntl.slot_nat i (SlotModel.FsRun.Pipe2.fd_small hf0)
  have s1 := SlotModel.FsRun.Fcntl.slot_nat i (SlotModel.FsRun.Pipe2.fd_small hf1)
  have g0 := SlotModel.FsRun.Fcntl.flag_nat i (SlotModel.FsRun.Pipe2.fd_small hf0)
  have g1 := SlotModel.FsRun.Fcntl.flag_nat i (SlotModel.FsRun.Pipe2.fd_small hf1)
  rw [SlotModel.FsRun.Pipe2.ofNat64 hf0] at s0
  rw [SlotModel.FsRun.Pipe2.ofNat64 hf1] at s1
  have hi := i.isLt
  unfold SlotModel.FsRun.Pipe2.installed
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _
    (Frame.afterWrite _ _ _ (.refl _) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_
  all_goals first
    | (intro p hp l u; unfold SavedArea at hp; omega)
    | omega

theorem saved_words {m n : Ram} (hw : Direct.UserCopy.Words 0x123fee8 0x200cae u m) (f : Frame SavedArea m n) :
    Direct.UserCopy.Words 0x123fee8 0x200cae u n :=
  SlotModel.FsRun.Pipe2.words_frame hw f fun _ lo hi => ⟨lo,hi⟩

variable [Kernel.Proofs.NetworkConfig]

theorem pipe2Tail (ctx : Pipe2Ctx w e i a h x)
    (tabA : Frame FsRun.TableBytes a.cpu.external h.cpu.external)
    (hU : ∀ r, U r → SlotModel.FsRecovery.Close.UsedAt a.cpu.external r)
    (mid : Pipe2Mid U w e sig b i l h x u l0 c0) (my : Matches ys (view c0))
    (pc : ys.pc = 0x202d7e) (sp : ys.regs[4] = 0x123fed0) (bp : ys.regs[5] = 0x123ff10)
    (r14 : ys.regs[14] = KernelObjects.FdPipe.procAddr i) {f0 f1 : Nat} (lt : f0 < f1) (hf1 : f1 < 32)
    (ax : ys.regs[0] = BitVec.ofNat 64 f0) (r12 : ys.regs[12] = BitVec.ofNat 64 f1)
    (first : KernelObjects.FdPipe.firstFree ys.ram (KernelObjects.FdPipe.procAddr i) 0 32 = BitVec.ofNat 64 f0)
    (second : KernelObjects.FdPipe.firstFree ys.ram (KernelObjects.FdPipe.procAddr i) (f0+1) (32-(f0+1)) =
      BitVec.ofNat 64 f1) :
    ∃ m, Resume.PlanCost e sig (Pipe2Tick U w e sig b) m l0 c0
      (fun l2 c => Pipe2Done U w e sig b i l h x l2 c) := by
  have hw := ctx.hw
  have hf0 : f0 < 32 := by omega
  have recY : Frame FsRun.Records h.cpu.external ys.ram :=
    mid.recs.trans (inputs_back my.mem fun _ hq => FsRun.Records.input hq)
  have keepY : Frame (Pipe2Keep i) h.cpu.external ys.ram :=
    mid.keep.trans (inputs_back my.mem fun _ hq => hq.1)
  have tabY : Frame FsRun.TableBytes h.cpu.external ys.ram :=
    recY.mono fun _ => FsRun.TableBytes.records
  have wordsY := words_back mid.words my.mem
  have out : ∀ q, KernelObjects.FdPipe.PipeCreate.firstPipe ys.ram 0 16 = some q →
      ∀ r : Fin 4, r.val = q → ¬ U r := by
    intro q hq r hr hu
    obtain ⟨_,_,zero,_⟩ := SlotModel.FsRun.Pipe2.firstPipe_some hq
    have used := hU r hu
    unfold SlotModel.FsRecovery.Close.UsedAt at used
    have area := FsRun.TableBytes.pipe ⟨r.val,by omega⟩
    have same : ramReadU32 ys.ram (Transport.pipeAddr FsRun.lm r.val) =
        ramReadU32 a.cpu.external (Transport.pipeAddr FsRun.lm r.val) :=
      LoaderSpan.word32 (tabA.trans tabY) _ (fun j hj => area.byte j (by omega))
    have ld := PrepMap.load32 ys.ram (a := Transport.pipeAddr FsRun.lm r.val)
      (by have := FsRun.pipe_nat (p := r.val) (by omega); omega)
    rw [same,used] at ld
    subst hr
    unfold FsRun.Create.used at zero
    rw [zero] at ld
    exact absurd ld (by decide)
  obtain ⟨n1,cert1⟩ := SlotModel.FsRun.Pipe2.callA (U := U) pc sp bp out
  refine (RunGuardCold.Cost.bindVariable (S := fun l2 c => Pipe2Done U w e sig b i l h x l2 c)
    (Pipe2Seg.follow (b := b) (l := l0) ctx.he mid.seg.ready mid.seg.kernel my cert1) ?_).elim fun _ pl => ⟨_,pl⟩
  rintro l1 c1 ⟨seg1,wv,cd,m1⟩
  rcases cd.result with ⟨pc1,ax1,fr1⟩ | ⟨pc1,ax1,q,j1,j2,m0,fp,rows,fr0,ram1⟩
  ·
    have mid1 : Pipe2Mid U w e sig b i l h x u l1 c1 :=
      ⟨mid.seg.trans seg1,
        (keepY.trans (fr1.mono fun p hp => keep_window (by decide) (by decide) p hp)).trans
          (m1.mem.mono fun _ hq => hq.1),
        (recY.trans (fr1.mono fun p hp => records_window (by decide) p hp)).trans
          (m1.mem.mono fun _ hq => FsRun.Records.input hq),
        words_inputs (SlotModel.FsRun.Pipe2.words_frame wordsY fr1 fun p lo hi w => by
          unfold Window at w; omega) m1.mem,
        mid.saves⟩
    exact pipe2Epi ctx mid1 m1 pc1 cd.sp (.inr (.inr ax1))
  ·
    have hq : q < 16 := by
      have := (SlotModel.FsRun.Pipe2.firstPipe_some fp).2.1
      omega
    obtain ⟨_,_,unusedQ,_⟩ := SlotModel.FsRun.Pipe2.firstPipe_some fp
    have cert2 := SlotModel.FsRun.Pipe2.installsA (U := U) (p := i) pc1 cd.sp (cd.bp.trans bp)
      (cd.r14.trans r14) (cd.r13.trans ax) (cd.r12.trans r12) hf0 hf1 rows.lt1 rows.lt2 ram1
    refine (RunGuardCold.Cost.bindVariable (S := fun l2 c => Pipe2Done U w e sig b i l h x l2 c)
      (Pipe2Seg.follow (b := b) (l := l1) ctx.he seg1.ready seg1.kernel m1 cert2) ?_).elim fun _ pl => ⟨_,pl⟩
    rintro l2 c2 ⟨seg2,zc,⟨p2,sp2,dx2,cx2,di2,_,A0,A1,F0,F1,V0,V1,ramz,a0,a1,_,_⟩,m2⟩
    have r2 (t : Nat) (ht : t < 32) : (view c2).regs[t] = zc.regs[t] := by rw [m2.regs]
    have keepZ : Frame (Pipe2Keep i) ys.ram zc.ram := by
      rw [ramz]
      exact ((((fr0.mono fun p hp => keep_window (by decide) (by decide) p hp).trans
        (keep_alloc (i := i) hq rows.lt1 rows.lt2)).trans
        (keep_installed (i := i) A0 A1 F0 F1 hf0 hf1)).trans
        (keep_stack _ _ _ (by decide) (by decide))).trans (keep_stack _ _ _ (by decide) (by decide))
    have savedZ : Frame SavedArea ys.ram zc.ram := by
      rw [ramz]
      exact ((((fr0.mono fun p hp w => by unfold SavedArea at hp; unfold Window at w; omega).trans
        (saved_alloc hq rows.lt1 rows.lt2)).trans (saved_installed (i := i) A0 A1 F0 F1 hf0 hf1)).trans
        (saved_stack _ _ _ (by decide) (by decide))).trans (saved_stack _ _ _ (by decide) (by decide))
    have seg02 := (mid.seg.trans seg1).trans seg2
    have keep2 : Frame (Pipe2Keep i) h.cpu.external c2.cpu.external :=
      (keepY.trans keepZ).trans (m2.mem.mono fun _ hq => hq.1)
    obtain ⟨ready2,hm2,root2,io2,image2⟩ := ctx.at seg02 keep2
    have at2 : SlotModel.FsRun.Pipe2.AtCopy i (view c2) :=
      ⟨m2.pc.trans p2,(r2 4 (by decide)).trans sp2,
        (r2 7 (by decide)).trans (di2.trans (SlotModel.FsRun.Pipe2.proc_eq i)),
        (r2 2 (by decide)).trans dx2,(r2 1 (by decide)).trans cx2⟩
    have words2 := words_inputs (saved_words wordsY savedZ) m2.mem
    obtain ⟨n3,track⟩ := SlotModel.FsRun.Pipe2.copyReturnP hw at2 io2.data (image2.slots i)
      (io2.slots i) seg02.ready.present words2
    refine ⟨n3,(Pipe2Seg.widen (U := U) (pipe2TrackSeg (b := b) (l := l2) (i := i) ctx.he hw ready2
      seg2.kernel hm2 root2 fun ci => track ci)).weaken ?_⟩
    rintro l3 c ⟨seg3,z,⟨y,v,res,keep4,ramv,ret⟩,mem,pcz,regsz⟩
    have zr (t : Nat) (ht : t < 32) : (view c).regs[t] = z.regs[t] := by rw [regsz]
    have copyF : Frame (fun p => ¬ Window 0x123fec8 8 p ∧ ¬ Direct.UserCopy.Bulk.scratch 0x123fe80 p ∧
        ¬ Direct.UserCopy.Bulk.dest true i 0x123fed8 (8 : Addr).toNat p) (view c2).ram z.ram := by
      rw [ret.mem,ramv]
      exact ((SlotModel.FsRun.Pipe2.copy_frameA at2).mono fun _ hp => hp.1).trans
        (res.frame.mono fun _ hp => hp.2)
    have keepC : Frame (Pipe2Keep i) c2.cpu.external c.cpu.external :=
      (copyF.mono fun p hp => ⟨keep_window (by decide) (by decide) p hp,keep_copy p hp⟩).trans
        (mem.mono fun _ hq => hq.1)
    have recC : Frame FsRun.Records zc.ram c.cpu.external :=
      ((m2.mem.mono fun _ hq => FsRun.Records.input hq).trans
        (copyF.mono fun p hp => ⟨records_window (by decide) p hp,records_copy p hp⟩)).trans
        (mem.mono fun _ hq => FsRun.Records.input hq)
    have pre : Frame FsRun.Records h.cpu.external m0 :=
      recY.trans (fr0.mono fun p hp => records_window (by decide) p hp)
    have free0 : memLoad h.cpu.external (Transport.fdAddr FsRun.lm i ⟨f0,hf0⟩) 16 = 0#16 :=
      SlotModel.FsRun.Pipe2.start_cell tabY (k := i) (d := ⟨f0,hf0⟩)
        (SlotModel.FsRun.Pipe2.free_found hf0 (by omega) first)
    have free1 : memLoad h.cpu.external (Transport.fdAddr FsRun.lm i ⟨f1,hf1⟩) 16 = 0#16 :=
      SlotModel.FsRun.Pipe2.start_cell tabY (k := i) (d := ⟨f1,hf1⟩)
        (SlotModel.FsRun.Pipe2.free_found hf1 (by omega) second)
    have zero1 := SlotModel.FsRun.Pipe2.start_row tabY (j := ⟨j1,rows.lt1⟩) rows.free1
    have zero2 := SlotModel.FsRun.Pipe2.start_row tabY (j := ⟨j2,rows.lt2⟩) rows.free2
    have freeQ : memLoad h.cpu.external (Transport.pipeAddr FsRun.lm q) 32 = 0 :=
      (tabY.load (n := 32) (SlotModel.FsRun.Pipe2.table_pipe ⟨q,hq⟩)).symm.trans unusedQ
    have ne : (⟨j1,rows.lt1⟩ : Fin 128) ≠ ⟨j2,rows.lt2⟩ := fun e => rows.ne (congrArg Fin.val e).symm
    have fne : (⟨f0,hf0⟩ : Fin 32) ≠ ⟨f1,hf1⟩ := fun e => Nat.ne_of_lt lt (congrArg Fin.val e)
    have preT : Frame FsRun.TableBytes h.cpu.external m0 := pre.mono fun _ => FsRun.TableBytes.records
    have recCT : Frame FsRun.TableBytes zc.ram c.cpu.external := recC.mono fun _ => FsRun.TableBytes.records
    have ax3 : (view c).regs[0] = y.regs[0] := by
      rw [zr 0 (by decide),ret.regs 0 (by decide) (by decide),keep4 0 (by decide) (by decide)]
    refine ⟨seg02.trans seg3,pcz.trans ret.pc,(zr 4 (by decide)).trans (ret.sp.trans (by decide)),?_,?_,
      keep2.trans keepC,fun rt => SlotModel.FsRun.Pipe2.final_runtime (q := ⟨q,hq⟩)
        (f0 := ⟨f0,hf0⟩) (f1 := ⟨f1,hf1⟩) (j1 := ⟨j1,rows.lt1⟩) (j2 := ⟨j2,rows.lt2⟩) rt pre ramz recC
        a0 a1 ne fne free0 free1 zero1 zero2 (SlotModel.FsRun.Pipe2.start_unused tabY
          (q := ⟨q,hq⟩) unusedQ),?_,
      .inr (SlotModel.FsRun.Pipe2.made_of (q := ⟨q,hq⟩) (f0 := ⟨f0,hf0⟩) (f1 := ⟨f1,hf1⟩)
        (j1 := ⟨j1,rows.lt1⟩) (j2 := ⟨j2,rows.lt2⟩) preT ramz recCT a0 a1 ne fne zero1 zero2 freeQ free0 free1)⟩
    · rw [zr 3 (by decide),ret.bx]
      exact mid.saves 3 (by decide) (by decide)
    · rw [zr 15 (by decide),ret.r15]
      exact mid.saves 15 (by decide) (by decide)
    · rw [ax3]
      rcases res.classify with h0 | hf
      · exact .inr (.inr (.inr h0))
      · exact .inr (.inl (hf.trans rfl))

end Kernel.Proofs.Direct.RunGuardCold.Fresh
