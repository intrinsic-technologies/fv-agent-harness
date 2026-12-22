import Kernel.Proofs.FsSyscallPipe2Head

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def PipeEdit (i : Fin 16) (m n : Ram) : Prop :=
  Frame FsRun.Records m n ∨
    ∃ (a : Ram) (q : Fin 16) (j1 j2 : Fin 128) (f0 f1 : Fin 32)
      (A0 A1 : BitVec 16) (F0 F1 : BitVec 8),
      Frame FsRun.Records m a ∧ j1 ≠ j2 ∧ f0 ≠ f1 ∧
      A0.toNat = j1.val+1 ∧ A1.toNat = j2.val+1 ∧
      memLoad m (Transport.fdAddr FsRun.lm i f0) 16 = 0#16 ∧
      memLoad m (Transport.fdAddr FsRun.lm i f1) 16 = 0#16 ∧
      memLoad m (Transport.openFileAddr FsRun.lm j1.val) 32 = 0#32 ∧
      memLoad m (Transport.openFileAddr FsRun.lm j2.val) 32 = 0#32 ∧
      Frame FsRun.Records (SlotModel.FsRun.Pipe2.installed
        (SlotModel.FsRun.Pipe2.allocRam a q.val j1.val j2.val) i f0.val f1.val
          A0 A1 F0 F1) n

open SlotModel.FsRun.Pipe2 (Outer alloc_outer installed_outer stack_records)

theorem PipeEdit.metadata {i : Fin 16} {m n : Ram} (edit : PipeEdit i m n) :
    Frame FsRun.Metadata m n := by
  have recs : ∀ {p}, FsRun.Metadata p → FsRun.Records p :=
    fun hp => FsRun.TableBytes.records (.inl hp)
  rcases edit with fr | ⟨a,q,j1,j2,f0,f1,A0,A1,F0,F1,pre,_,_,_,_,_,_,_,_,post⟩
  · exact fr.mono fun _ hp => recs hp
  have middle := (alloc_outer (m0 := a) q.isLt j1.isLt j2.isLt).trans
    (installed_outer (i := i) A0 A1 F0 F1 f0.isLt f1.isLt)
  refine ((pre.mono fun _ hp => recs hp).trans (middle.mono ?_)).trans (post.mono fun _ hp => recs hp)
  intro p hp
  unfold FsRun.Metadata at hp
  unfold Outer
  rcases hp with h | h <;> (try unfold Window at h) <;> omega

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c0 : PlatformState} {l l0 : Nat} {i : Fin 16} {U : Fin 4 → Prop} {x u y ys : View}

variable [Kernel.Proofs.NetworkConfig]

theorem pipe2EpiEdit (ctx : Pipe2Ctx w e i a h x) (mid : Pipe2Mid U w e sig b i l h x u l0 c0)
    (my : Matches y (view c0)) (pc : y.pc = 0x202d09) (sp : y.regs[4] = 0x123fed0)
    (rax : y.regs[0] = 0xffffffffffffffea ∨ y.regs[0] = 0xfffffffffffffff2 ∨
      y.regs[0] = 0xffffffffffffffe8) :
    ∃ m, Resume.PlanCost e sig (Pipe2Tick U w e sig b) m l0 c0
      (fun l2 c => Pipe2Done U w e sig b i l h x l2 c ∧
        PipeEdit i h.cpu.external c.cpu.external) := by
  obtain ⟨ready,hm,root,_,_⟩ := ctx.at mid.seg mid.keep
  have r (t : Nat) (ht : t < 32) : (view c0).regs[t] = y.regs[t] := by rw [my.regs]
  have pc0 : (view c0).pc = 0x202d09 := my.pc.trans pc
  have sp0 : (view c0).regs[4] = 0x123fed0 := (r 4 (by decide)).trans sp
  have cert := SlotModel.FsRun.Pipe2.epilogueK pc0 sp0 mid.words
  refine ⟨8,(Pipe2Seg.widen (U := U) (pipe2StackSeg (b := b) (l := l0) (i := i) ctx.he ctx.hw
    ready mid.seg.kernel hm root cert)).weaken ?_⟩
  rintro l2 c ⟨seg2,z,⟨v,keep4,ram,ret⟩,mem,pcz,regsz⟩
  have zr (t : Nat) (ht : t < 32) : (view c).regs[t] = z.regs[t] := by rw [regsz]
  have back (q : Addr) : peek z.ram q = peek c0.cpu.external q :=
    congrArg (fun m => peek m q) (ret.mem.trans ram)
  have keepC : Frame (Pipe2Keep i) c0.cpu.external c.cpu.external :=
    fun q hq => (mem q hq.1).trans (back q)
  have recC : Frame FsRun.Records c0.cpu.external c.cpu.external :=
    fun q hq => (mem q (FsRun.Records.input hq)).trans (back q)
  have ax : (view c).regs[0] = y.regs[0] := by
    rw [zr 0 (by decide),ret.regs 0 (by decide) (by decide),keep4 0 (by decide) (by decide),
      r 0 (by decide)]
  refine ⟨?_,.inl (mid.recs.trans recC)⟩
  refine ⟨mid.seg.trans seg2,pcz.trans ret.pc,?_,?_,?_,mid.keep.trans keepC,
    fun rt => rt.frame (mid.recs.trans recC),?_,
    .inl (FsRun.TableBytes.channels ((mid.recs.trans recC).mono fun _ => FsRun.TableBytes.records))⟩
  · exact (zr 4 (by decide)).trans (ret.sp.trans (by decide))
  · rw [zr 3 (by decide),ret.bx]
    exact mid.saves 3 (by decide) (by decide)
  · rw [zr 15 (by decide),ret.r15]
    exact mid.saves 15 (by decide) (by decide)
  · rw [ax]
    rcases rax with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h1))

theorem pipe2TailEdit (ctx : Pipe2Ctx w e i a h x)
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
      (fun l2 c => Pipe2Done U w e sig b i l h x l2 c ∧
        PipeEdit i h.cpu.external c.cpu.external) := by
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
  refine (RunGuardCold.Cost.bindVariable (S := fun l2 c => Pipe2Done U w e sig b i l h x l2 c ∧
        PipeEdit i h.cpu.external c.cpu.external)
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
    exact pipe2EpiEdit ctx mid1 m1 pc1 cd.sp (.inr (.inr ax1))
  ·
    have hq : q < 16 := by
      have := (SlotModel.FsRun.Pipe2.firstPipe_some fp).2.1
      omega
    obtain ⟨_,_,unusedQ,_⟩ := SlotModel.FsRun.Pipe2.firstPipe_some fp
    have cert2 := SlotModel.FsRun.Pipe2.installsA (U := U) (p := i) pc1 cd.sp (cd.bp.trans bp)
      (cd.r14.trans r14) (cd.r13.trans ax) (cd.r12.trans r12) hf0 hf1 rows.lt1 rows.lt2 ram1
    refine (RunGuardCold.Cost.bindVariable (S := fun l2 c => Pipe2Done U w e sig b i l h x l2 c ∧
        PipeEdit i h.cpu.external c.cpu.external)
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
    have edit : PipeEdit i h.cpu.external c.cpu.external := by
      have installed := recC
      rw [ramz] at installed
      refine .inr ⟨m0,⟨q,hq⟩,⟨j1,rows.lt1⟩,⟨j2,rows.lt2⟩,⟨f0,hf0⟩,⟨f1,hf1⟩,A0,A1,F0,F1,
        pre,ne,fne,a0,a1,free0,free1,zero1,zero2,?_⟩
      exact ((stack_records _ 0x123fed8 V0 (by decide) (by decide)).trans
        (stack_records _ 0x123fedc V1 (by decide) (by decide))).trans installed
    refine ⟨?_,edit⟩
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

theorem pipe2ScansEdit (ctx : Pipe2Ctx w e i a h x)
    (tabA : Frame FsRun.TableBytes a.cpu.external h.cpu.external)
    (hU : ∀ r, U r → SlotModel.FsRecovery.Close.UsedAt a.cpu.external r)
    (mid : Pipe2Mid U w e sig b i l h x u l0 c0) {z : View} (mz : Matches z (view c0))
    (pc : z.pc = 0x202d18) (sp : z.regs[4] = 0x123fed0) (bp : z.regs[5] = 0x123ff10)
    (r14 : z.regs[14] = KernelObjects.FdPipe.procAddr i) :
    ∃ m, Resume.PlanCost e sig (Pipe2Tick U w e sig b) m l0 c0
      (fun l2 c => Pipe2Done U w e sig b i l h x l2 c ∧
        PipeEdit i h.cpu.external c.cpu.external) := by
  obtain ⟨n1,cert1⟩ := SlotModel.FsRun.Pipe2.scansA (U := U) pc r14
  refine (RunGuardCold.Cost.bindVariable (S := fun l2 c => Pipe2Done U w e sig b i l h x l2 c ∧
        PipeEdit i h.cpu.external c.cpu.external)
    (Pipe2Seg.follow (b := b) (l := l0) ctx.he mid.seg.ready mid.seg.kernel mz cert1) ?_).elim fun _ pl => ⟨_,pl⟩
  rintro l1 c1 ⟨seg1,ys,sd,m1⟩
  have kz (t : Nat) (ht : t < 32) (n0 : t ≠ 0) (n1 : t ≠ 1) (n12 : t ≠ 12) : ys.regs[t] = z.regs[t] :=
    sd.keep t ht (by simp [n0,n1,n12])
  have back : Frame Inputs (view c0).ram ys.ram := by
    rw [sd.ram]
    exact inputs_back mz.mem fun _ hq => hq
  have mid1 : Pipe2Mid U w e sig b i l h x u l1 c1 :=
    ⟨mid.seg.trans seg1,(mid.keep.trans (back.mono fun _ hq => hq.1)).trans (m1.mem.mono fun _ hq => hq.1),
      (mid.recs.trans (back.mono fun _ hq => FsRun.Records.input hq)).trans
        (m1.mem.mono fun _ hq => FsRun.Records.input hq),
      words_inputs (words_inputs mid.words back) m1.mem,mid.saves⟩
  have sp1 : ys.regs[4] = 0x123fed0 :=
    (kz 4 (by decide) (by decide) (by decide) (by decide)).trans sp
  rcases sd.result with ⟨pc1,ax1⟩ | ⟨f0,f1,lt,hf1,pc1,ax1,r12,first,second⟩
  · exact pipe2EpiEdit ctx mid1 m1 pc1 sp1 (.inr (.inr (ax1.trans (by decide))))
  · exact pipe2TailEdit ctx tabA hU mid1 m1 pc1 sp1
      ((kz 5 (by decide) (by decide) (by decide) (by decide)).trans bp)
      ((kz 14 (by decide) (by decide) (by decide) (by decide)).trans r14) lt hf1 ax1 r12
      (by rw [sd.ram]; exact first) (by rw [sd.ram]; exact second)

theorem pipe2AccessEdit (ctx : Pipe2Ctx w e i a h x)
    (tabA : Frame FsRun.TableBytes a.cpu.external h.cpu.external)
    (hU : ∀ r, U r → SlotModel.FsRecovery.Close.UsedAt a.cpu.external r)
    (mid : Pipe2Mid U w e sig b i l h x u l0 c0)
    (at0 : SlotModel.FsRun.Pipe2.AtAccess i (view c0)) (bp : (view c0).regs[5] = 0x123ff10)
    (r14 : (view c0).regs[14] = KernelObjects.FdPipe.procAddr i) :
    ∃ m, Resume.PlanCost e sig (Pipe2Tick U w e sig b) m l0 c0
      (fun l2 c => Pipe2Done U w e sig b i l h x l2 c ∧
        PipeEdit i h.cpu.external c.cpu.external) := by
  obtain ⟨ready,hm,root,_,_⟩ := ctx.at mid.seg mid.keep
  by_cases acc : SlotModel.FsRun.Pipe2.access i (view c0).ram (view c0) = 0
  · obtain ⟨n1,cert1⟩ := SlotModel.FsRun.Pipe2.accessK at0 (Frame.refl (view c0).ram)
    refine (RunGuardCold.Cost.bindVariable (S := fun l2 c => Pipe2Done U w e sig b i l h x l2 c ∧
        PipeEdit i h.cpu.external c.cpu.external) (Pipe2Seg.widen (U := U)
      (pipe2StackSeg (b := b) (l := l0) (i := i) ctx.he ctx.hw ready mid.seg.kernel hm root cert1)) ?_).elim fun _ pl => ⟨_,pl⟩
    rintro l1 c1 ⟨seg1,z,tz,memz,pcz,regsz⟩
    let z' : View := ⟨z.pc,z.regs,(view c1).flags,z.ram⟩
    have mz : Matches z' (view c1) := ⟨pcz,regsz,rfl,memz⟩
    have kz (t : Nat) (ht : t < 32) (n0 : t ≠ 0) (n1 : t ≠ 1) (n2 : t ≠ 2) (n4 : t ≠ 4) (n6 : t ≠ 6)
        (n7 : t ≠ 7) (n8 : t ≠ 8) (n9 : t ≠ 9) : z.regs[t] = (view c0).regs[t] :=
      tz.regs t ht (by simp [n0,n1,n2,n4,n6,n7,n8,n9])
    have fr : Frame (fun p => ¬ Window 0x123fec0 16 p) (view c0).ram z.ram := tz.frame
    have mid1 : Pipe2Mid U w e sig b i l h x u l1 c1 :=
      ⟨mid.seg.trans seg1,
        (mid.keep.trans (fr.mono fun p hp => keep_window (by decide) (by decide) p hp)).trans
          (memz.mono fun _ hq => hq.1),
        (mid.recs.trans (fr.mono fun p hp => records_window (by decide) p hp)).trans
          (memz.mono fun _ hq => FsRun.Records.input hq),
        words_inputs (SlotModel.FsRun.Pipe2.words_frame mid.words fr fun p lo hi w => by
          unfold Window at w; omega) memz,
        mid.saves⟩
    have pcz' : z'.pc = 0x202d18 := by
      change z.pc = 0x202d18
      rw [tz.pc,ite_eq_left acc]
    exact pipe2ScansEdit ctx tabA hU mid1 mz pcz' tz.sp
      ((kz 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans bp)
      ((kz 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans r14)
  · obtain ⟨n1,cert1⟩ := SlotModel.FsRun.Pipe2.accessFailK at0 mid.words acc
    refine ⟨n1,(Pipe2Seg.widen (U := U) (pipe2StackSeg (b := b) (l := l0) (i := i) ctx.he ctx.hw
      ready mid.seg.kernel hm root cert1)).weaken ?_⟩
    rintro l2 c ⟨seg2,z,⟨t,v,tt,keep4,ramv,ret⟩,mem,pcz,regsz⟩
    have zr (k : Nat) (hk : k < 32) : (view c).regs[k] = z.regs[k] := by rw [regsz]
    have fr : Frame (fun p => ¬ Window 0x123fec0 16 p) (view c0).ram z.ram := by
      rw [ret.mem,ramv]
      exact tt.frame
    have keepC : Frame (Pipe2Keep i) c0.cpu.external c.cpu.external :=
      (fr.mono fun p hp => keep_window (by decide) (by decide) p hp).trans (mem.mono fun _ hq => hq.1)
    have recC : Frame FsRun.Records c0.cpu.external c.cpu.external :=
      (fr.mono fun p hp => records_window (by decide) p hp).trans
        (mem.mono fun _ hq => FsRun.Records.input hq)
    have ax : (view c).regs[0] = 0xfffffffffffffff2 := by
      rw [zr 0 (by decide),ret.regs 0 (by decide) (by decide),keep4 0 (by decide) (by decide)]
      exact tt.ax
    refine ⟨?_,.inl (mid.recs.trans recC)⟩
    refine ⟨mid.seg.trans seg2,pcz.trans ret.pc,(zr 4 (by decide)).trans (ret.sp.trans (by decide)),
      ?_,?_,mid.keep.trans keepC,fun rt => rt.frame (mid.recs.trans recC),.inr (.inl ax),
      .inl (FsRun.TableBytes.channels ((mid.recs.trans recC).mono fun _ => FsRun.TableBytes.records))⟩
    · rw [zr 3 (by decide),ret.bx]
      exact mid.saves 3 (by decide) (by decide)
    · rw [zr 15 (by decide),ret.r15]
      exact mid.saves 15 (by decide) (by decide)

theorem pipe2BodyEdit (ctx : Pipe2Ctx w e i a h x)
    (tabA : Frame FsRun.TableBytes a.cpu.external h.cpu.external)
    (hU : ∀ r, U r → SlotModel.FsRecovery.Close.UsedAt a.cpu.external r) :
    ∃ m, Resume.PlanCost e sig (Pipe2Tick U w e sig b) m l h
      (fun l2 c => Pipe2Done U w e sig b i l h x l2 c ∧
        PipeEdit i h.cpu.external c.cpu.external) := by
  have mt := ctx.entry
  have entryK : Frame (Pipe2Keep i) h.cpu.external x.ram := inputs_back mt.mem fun _ hq => hq.1
  have entryR : Frame FsRun.Records h.cpu.external x.ram :=
    inputs_back mt.mem fun _ hq => FsRun.Records.input hq
  by_cases good : SlotModel.FsRun.Pipe2.flagsOk x
  · have cert := SlotModel.FsRun.Pipe2.frontA ctx.pc ctx.sp ctx.ret good
    refine (RunGuardCold.Cost.bindVariable (S := fun l2 c => Pipe2Done U w e sig b i l h x l2 c ∧
        PipeEdit i h.cpu.external c.cpu.external)
      (Pipe2Seg.followAll (U := U) (b := b) (l := l) ctx.he ctx.rd ctx.kc mt cert) ?_).elim fun _ pl => ⟨_,pl⟩
    rintro l1 c1 ⟨seg1,y,fy,m1⟩
    obtain ⟨u,saves,ramu,ramy,words⟩ := fy.saves
    have yr (t : Nat) (ht : t < 32) : (view c1).regs[t] = y.regs[t] := by rw [m1.regs]
    have keepY : Frame (Pipe2Keep i) x.ram y.ram := by
      rw [ramy,← ramu]
      exact keep_saved u
    have recY : Frame FsRun.Records x.ram y.ram := by
      rw [ramy,← ramu]
      exact records_saved u
    have mid1 : Pipe2Mid U w e sig b i l h x u l1 c1 :=
      ⟨seg1,(entryK.trans keepY).trans (m1.mem.mono fun _ hq => hq.1),
        (entryR.trans recY).trans (m1.mem.mono fun _ hq => FsRun.Records.input hq),
        words_inputs words m1.mem,saves⟩
    obtain ⟨_,_,_,io1,_⟩ := ctx.at mid1.seg mid1.keep
    have at1 : SlotModel.FsRun.Pipe2.AtAccess i (view c1) :=
      ⟨m1.pc.trans fy.pc,(yr 4 (by decide)).trans fy.sp,
        (yr 7 (by decide)).trans (fy.arg.trans ctx.proc),(yr 2 (by decide)).trans fy.len,
        (yr 1 (by decide)).trans fy.mode,io1.data⟩
    exact pipe2AccessEdit ctx tabA hU mid1 at1 ((yr 5 (by decide)).trans fy.bp)
      ((yr 14 (by decide)).trans (fy.proc.trans (ctx.proc.trans (SlotModel.FsRun.Pipe2.proc_eq i).symm)))
  · have cert := SlotModel.FsRun.Pipe2.flagsBad ctx.pc ctx.sp ctx.ret good
    refine ⟨4,(Pipe2Seg.followAll (U := U) (b := b) (l := l) ctx.he ctx.rd ctx.kc mt cert).weaken ?_⟩
    rintro l1 c ⟨seg1,y,⟨py,sy,ay,ky,ry⟩,m1⟩
    have yr (t : Nat) (ht : t < 32) : (view c).regs[t] = y.regs[t] := by rw [m1.regs]
    have same : Frame Inputs x.ram y.ram := by rw [ry]; exact Frame.refl _
    have keepC : Frame (Pipe2Keep i) h.cpu.external c.cpu.external :=
      (entryK.trans (same.mono fun _ hq => hq.1)).trans (m1.mem.mono fun _ hq => hq.1)
    have recC : Frame FsRun.Records h.cpu.external c.cpu.external :=
      (entryR.trans (same.mono fun _ hq => FsRun.Records.input hq)).trans
        (m1.mem.mono fun _ hq => FsRun.Records.input hq)
    refine ⟨?_,.inl recC⟩
    refine ⟨seg1,m1.pc.trans py,(yr 4 (by decide)).trans sy,
      (yr 3 (by decide)).trans (ky 3 (by decide) (by decide)),
      (yr 15 (by decide)).trans (ky 15 (by decide) (by decide)),keepC,fun rt => rt.frame recC,
      .inl ((yr 0 (by decide)).trans ay),
      .inl (FsRun.TableBytes.channels (recC.mono fun _ => FsRun.TableBytes.records))⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh
