import Kernel.Proofs.ChildCreateReturn
import Kernel.Proofs.ChildCreateBytes
import Kernel.Proofs.ChildCreateHeader

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold.Fresh
open SlotModel.FsRun.Pipe2 (final_installed final_ends final_header final_runtime made_of start_unused start_refs)
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c0 src : PlatformState} {l l0 : Nat} {U : Fin 4 → Prop} {x u ys : View}

section
open SlotModel.FsRun.Pipe2
open SlotModel.FsRecovery.Close (ReleaseP)
open Kernel.Proofs.KernelObjects.FdPipe (procAddr)

private theorem installPair {v : View} {m : Ram} {q j k : Nat}
    (pc : v.pc = 0x202d97) (sp : v.regs[4] = 0x123fed0) (bp : v.regs[5] = 0x123ff10)
    (proc : v.regs[14] = procAddr 1) (rd : v.regs[13] = 2) (wr : v.regs[12] = 3)
    (flags : v.regs[15] = 0) (hj : j < 128) (hk : k < 128)
    (ram : v.ram = allocRam m q j k) :
    Registry.PC.Avoid.Cert (ReleaseP U) (5 + (4 + 6)) v (fun z =>
      z.pc = 0x202dde ∧ z.regs[4] = 0x123fed0 ∧ z.regs[2] = 0x123fed8 ∧ z.regs[1] = 8 ∧
      z.regs[7] = procAddr 1 ∧ z.regs[6] = v.regs[3] ∧
      ∃ (A B : BitVec 16) (V W : BitVec 32),
        z.ram = memStore (memStore (SlotModel.FsRun.Pipe2.installed (allocRam m q j k) 1 2 3 A B 0 0)
          0x123fed8 V) 0x123fedc W ∧
        A.toNat = j+1 ∧ B.toNat = k+1 ∧ V.toNat = 2 ∧ W.toNat = 3) := by
  have first : memLoad v.ram 0x123fee0 32 = BitVec.ofNat 32 j := by
    rw [ram]; exact alloc_rd1 hk
  refine (installFirst (U := U) (f0 := 2) pc bp proc rd (by decide) first hj).bind ?_
  rintro a ⟨pa,ka,shift,A,F,ma,ha,hf⟩
  have zero : F = 0 := BitVec.eq_of_toNat_eq (by rw [hf,flags] <;> rfl)
  subst F
  have second : memLoad a.ram 0x123fee4 32 = BitVec.ofNat 32 k := by
    rw [ma,read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide),ram]
    exact alloc_rd2
  refine (installSecond (U := U) (f1 := 3) pa ((ka 5 (by decide) (by decide)).trans bp)
    ((ka 14 (by decide) (by decide)).trans proc)
    ((ka 12 (by decide) (by decide)).trans wr) (by decide) second hk).bind ?_
  rintro b ⟨pb,kb,B,G,mb,hb,hg⟩
  have zero : G = 0 := BitVec.eq_of_toNat_eq (by rw [hg,shift,flags] <;> rfl)
  subst G
  have saved (i : Nat) (hi : i < 32) (nz : i ≠ 0) (nf : i ≠ 15) :
      b.regs[i] = v.regs[i] :=
    (kb i hi (by simp [nz])).trans (ka i hi (by simp [nz,nf]))
  refine (outsA (U := U) (f0 := 2) (f1 := 3) pb
    ((saved 5 (by decide) (by decide) (by decide)).trans bp)
    ((saved 13 (by decide) (by decide) (by decide)).trans rd)
    ((saved 12 (by decide) (by decide) (by decide)).trans wr) (by decide) (by decide)).weaken ?_
  rintro z ⟨pz,dx,cx,di,si,kz,V,W,mz,hv,hw⟩
  refine ⟨pz,(kz 4 (by decide) (by decide)).trans
    ((saved 4 (by decide) (by decide) (by decide)).trans sp),dx,cx,
    di.trans ((saved 14 (by decide) (by decide) (by decide)).trans proc),
    si.trans (saved 3 (by decide) (by decide) (by decide)),A,B,V,W,?_,ha,hb,hv,hw⟩
  rw [mz,mb,ma,ram] <;> rfl

private theorem inheritedPair {m n : Ram} {A B : BitVec 16} {V W : BitVec 32}
    {c : PlatformState}
    (image : n = memStore (memStore (SlotModel.FsRun.Pipe2.installed m 1 2 3 A B 0 0) 0x123fed8 V) 0x123fedc W)
    (post : Frame FsRun.TableBytes n c.cpu.external) :
    Inheritable c 1 2 ∧ Inheritable c 1 3 := by
  have flag (d : Fin 32) :
      (FsRecovery.entry c.cpu.external 1 d).extractLsb' 16 8 =
        memLoad n (Transport.fdAddr FsRun.lm 1 d + 2) 8 :=
    (FsRecovery.entry_flag _ _ _).trans
      (post.load (n := 8) ((FsRun.TableBytes.fd 1 d).sub 2 1 (by decide)))
  unfold Inheritable
  rw [flag 2,flag 3,image,SlotModel.FsRun.Pipe2.installed]
  constructor
  · rw [read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide),
      read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide)]
    have addr : Transport.fdAddr FsRun.lm 1 2 + 2 =
        SlotModel.FsRun.Fcntl.flagAddr 1 (BitVec.ofNat 64 2) := by decide
    rw [addr,read_back _ _ _ rfl (by decide)] <;> rfl
  · rw [read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide)]
    have addr : Transport.fdAddr FsRun.lm 1 3 + 2 =
        SlotModel.FsRun.Fcntl.flagAddr 1 (BitVec.ofNat 64 3) := by decide
    rw [addr,read_back _ _ _ rfl (by decide)] <;> rfl
end

variable [Kernel.Proofs.NetworkConfig]

theorem install (st : Start w src h x)
    (accepted : Writable h.cpu.external 1 x.regs[6]) (array : ys.regs[3] = x.regs[6])
    (flags : ys.regs[15] = 0)
    (ctx : Pipe2Ctx w e 1 a h x)
    (tabA : Frame FsRun.TableBytes a.cpu.external h.cpu.external)
    (hU : ∀ r, U r → SlotModel.FsRecovery.Close.UsedAt a.cpu.external r)
    (mid : Pipe2Mid U w e sig b 1 l h x u l0 c0) (my : Matches ys (view c0))
    (pc : ys.pc = 0x202d7e) (sp : ys.regs[4] = 0x123fed0) (bp : ys.regs[5] = 0x123ff10)
    (r14 : ys.regs[14] = KernelObjects.FdPipe.procAddr 1) {f0 f1 : Nat} (lt : f0 < f1) (hf1 : f1 < 32)
    (ax : ys.regs[0] = BitVec.ofNat 64 f0) (r12 : ys.regs[12] = BitVec.ofNat 64 f1)
    (first : KernelObjects.FdPipe.firstFree ys.ram (KernelObjects.FdPipe.procAddr 1) 0 32 = BitVec.ofNat 64 f0)
    (second : KernelObjects.FdPipe.firstFree ys.ram (KernelObjects.FdPipe.procAddr 1) (f0+1) (32-(f0+1)) =
      BitVec.ofNat 64 f1) :
    ∃ m, Resume.PlanCost e sig (Pipe2Tick U w e sig b) m l0 c0
      (fun l2 c => Done src U w e sig b l h x l2 c) := by
  have hw := ctx.hw
  have hf0 : f0 < 32 := by omega
  have recY : Frame FsRun.Records h.cpu.external ys.ram :=
    mid.recs.trans (inputs_back my.mem fun _ hq => FsRun.Records.input hq)
  have keepY : Frame (Pipe2Keep 1) h.cpu.external ys.ram :=
    mid.keep.trans (inputs_back my.mem fun _ hq => hq.1)
  have tabY : Frame FsRun.TableBytes h.cpu.external ys.ram :=
    recY.mono fun _ => FsRun.TableBytes.records
  obtain ⟨e0,e1⟩ := (st.free.frame (st.entry.trans tabY)).found hf0 hf1 first second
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
  refine (RunGuardCold.Cost.bindVariable (S := fun l2 c => Done src U w e sig b l h x l2 c)
    (Pipe2Seg.follow (b := b) (l := l0) ctx.he mid.seg.ready mid.seg.kernel my cert1) ?_).elim fun _ pl => ⟨_,pl⟩
  rintro l1 c1 ⟨seg1,wv,cd,m1⟩
  rcases cd.result with ⟨pc1,ax1,fr1⟩ | ⟨pc1,ax1,q,j1,j2,m0,fp,rows,fr0,ram1⟩
  ·
    have mid1 : Pipe2Mid U w e sig b 1 l h x u l1 c1 :=
      ⟨mid.seg.trans seg1,
        (keepY.trans (fr1.mono fun p hp => keep_window (by decide) (by decide) p hp)).trans
          (m1.mem.mono fun _ hq => hq.1),
        (recY.trans (fr1.mono fun p hp => records_window (by decide) p hp)).trans
          (m1.mem.mono fun _ hq => FsRun.Records.input hq),
        words_inputs (SlotModel.FsRun.Pipe2.words_frame wordsY fr1 fun p lo hi w => by
          unfold Window at w; omega) m1.mem,
        mid.saves⟩
    exact errorReturn st ctx mid1 m1 pc1 cd.sp (.inr (.inr ax1))
  ·
    have hq : q < 16 := by
      have := (SlotModel.FsRun.Pipe2.firstPipe_some fp).2.1
      omega
    obtain ⟨_,_,unusedQ,_⟩ := SlotModel.FsRun.Pipe2.firstPipe_some fp
    have cert2 := installPair (U := U) pc1 cd.sp (cd.bp.trans bp) (cd.r14.trans r14)
      (by rw [cd.r13,ax,e0] <;> rfl) (by rw [cd.r12,r12,e1] <;> rfl)
      (cd.r15.trans flags) rows.lt1 rows.lt2 ram1
    refine (RunGuardCold.Cost.bindVariable (S := fun l2 c => Done src U w e sig b l h x l2 c)
      (Pipe2Seg.follow (b := b) (l := l1) ctx.he seg1.ready seg1.kernel m1 cert2) ?_).elim fun _ pl => ⟨_,pl⟩
    rintro l2 c2 ⟨seg2,zc,⟨p2,sp2,dx2,cx2,di2,si2,A0,A1,V0,V1,image,a0,a1,out0,out1⟩,m2⟩
    let F0 : BitVec 8 := 0
    let F1 : BitVec 8 := 0
    have ramz := image
    rw [← e0,← e1] at ramz
    have r2 (t : Nat) (ht : t < 32) : (view c2).regs[t] = zc.regs[t] := by rw [m2.regs]
    have keepZ : Frame (Pipe2Keep 1) ys.ram zc.ram := by
      rw [ramz]
      exact ((((fr0.mono fun p hp => keep_window (by decide) (by decide) p hp).trans
        (keep_alloc (i := 1) hq rows.lt1 rows.lt2)).trans
        (keep_installed (i := 1) A0 A1 F0 F1 hf0 hf1)).trans
        (keep_stack _ _ _ (by decide) (by decide))).trans (keep_stack _ _ _ (by decide) (by decide))
    have savedZ : Frame SavedArea ys.ram zc.ram := by
      rw [ramz]
      exact ((((fr0.mono fun p hp w => by unfold SavedArea at hp; unfold Window at w; omega).trans
        (saved_alloc hq rows.lt1 rows.lt2)).trans (saved_installed (i := 1) A0 A1 F0 F1 hf0 hf1)).trans
        (saved_stack _ _ _ (by decide) (by decide))).trans (saved_stack _ _ _ (by decide) (by decide))
    have seg02 := (mid.seg.trans seg1).trans seg2
    have keep2 : Frame (Pipe2Keep 1) h.cpu.external c2.cpu.external :=
      (keepY.trans keepZ).trans (m2.mem.mono fun _ hq => hq.1)
    obtain ⟨ready2,hm2,_,io2,image2⟩ := ctx.at seg02 keep2
    have at2 : SlotModel.FsRun.Pipe2.AtCopy 1 (view c2) :=
      ⟨m2.pc.trans p2,(r2 4 (by decide)).trans sp2,
        (r2 7 (by decide)).trans (di2.trans (SlotModel.FsRun.Pipe2.proc_eq 1)),
        (r2 2 (by decide)).trans dx2,(r2 1 (by decide)).trans cx2⟩
    have words2 := words_inputs (saved_words wordsY savedZ) m2.mem
    obtain ⟨n3,track⟩ := SlotModel.FsRun.Pipe2.copyReturnP hw at2 io2.data (image2.slots 1)
      (io2.slots 1) seg02.ready.present words2
    refine ⟨n3,(Pipe2Seg.widen (U := U) (trackSegment (b := b) (l := l2) (i := 1) ctx.he hw ready2
      seg2.kernel hm2 (track fun _ => by decide))).weaken ?_⟩
    rintro l3 c ⟨seg3,z,⟨y,v,res,keep4,ramv,ret⟩,mem,pcz,regsz,slot⟩
    have zr (t : Nat) (ht : t < 32) : (view c).regs[t] = z.regs[t] := by rw [regsz]
    have ptr : (view c2).regs[6] = x.regs[6] :=
      (r2 6 (by decide)).trans (si2.trans (cd.bx.trans array))
    have success := accepted.copied at2 keep2 ptr res
    have copyF : Frame (fun p => ¬ Window 0x123fec8 8 p ∧ ¬ Direct.UserCopy.Bulk.scratch 0x123fe80 p ∧
        ¬ Direct.UserCopy.Bulk.dest true 1 0x123fed8 (8 : Addr).toNat p) (view c2).ram z.ram := by
      rw [ret.mem,ramv]
      exact ((SlotModel.FsRun.Pipe2.copy_frameA at2).mono fun _ hp => hp.1).trans
        (res.frame.mono fun _ hp => hp.2)
    have keepC : Frame (Pipe2Keep 1) c2.cpu.external c.cpu.external :=
      (copyF.mono fun p hp => ⟨keep_window (by decide) (by decide) p hp,keep_copy p hp⟩).trans
        (mem.mono fun _ hq => hq.1)
    have recC : Frame FsRun.Records zc.ram c.cpu.external :=
      ((m2.mem.mono fun _ hq => FsRun.Records.input hq).trans
        (copyF.mono fun p hp => ⟨records_window (by decide) p hp,records_copy p hp⟩)).trans
        (mem.mono fun _ hq => FsRun.Records.input hq)
    have pre : Frame FsRun.Records h.cpu.external m0 :=
      recY.trans (fr0.mono fun p hp => records_window (by decide) p hp)
    have slotCopy : Frame (c6iMetalLayout.slotRange 1).contains y.ram c.cpu.external := by
      rw [ret.mem,ramv] at slot
      exact slot
    have data := delivered image out0 out1 m2.mem at2
      (image2.slots 1) res success keepC slotCopy
    rw [ptr,st.pointer] at data
    have free0 : memLoad h.cpu.external (Transport.fdAddr FsRun.lm 1 ⟨f0,hf0⟩) 16 = 0#16 :=
      SlotModel.FsRun.Pipe2.start_cell tabY (k := 1) (d := ⟨f0,hf0⟩)
        (SlotModel.FsRun.Pipe2.free_found hf0 (by omega) first)
    have free1 : memLoad h.cpu.external (Transport.fdAddr FsRun.lm 1 ⟨f1,hf1⟩) 16 = 0#16 :=
      SlotModel.FsRun.Pipe2.start_cell tabY (k := 1) (d := ⟨f1,hf1⟩)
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
    let row : Fin 16 := ⟨q,hq⟩
    let rd : Fin 128 := ⟨j1,rows.lt1⟩
    let wr : Fin 128 := ⟨j2,rows.lt2⟩
    let d0 : Fin 32 := ⟨f0,hf0⟩
    let d1 : Fin 32 := ⟨f1,hf1⟩
    have unused := start_unused tabY (q := row) unusedQ
    have done : Pipe2Done U w e sig b 1 l h x l3 c := by
      refine ⟨seg02.trans seg3,pcz.trans ret.pc,(zr 4 (by decide)).trans (ret.sp.trans (by decide)),?_,?_,
        keep2.trans keepC,fun rt => final_runtime (q := row) (f0 := d0) (f1 := d1)
          (j1 := rd) (j2 := wr) rt pre ramz recC a0 a1 ne fne free0 free1 zero1 zero2 unused,
        .inr (.inr (.inr (ax3.trans success))),
        .inr (made_of (q := row) (f0 := d0) (f1 := d1) (j1 := rd) (j2 := wr)
          preT ramz recCT a0 a1 ne fne zero1 zero2 freeQ free0 free1)⟩
      · rw [zr 3 (by decide),ret.bx]
        exact mid.saves 3 (by decide) (by decide)
      · rw [zr 15 (by decide),ret.r15]
        exact mid.saves 15 (by decide) (by decide)
    have cells := final_installed (q := row) (f0 := d0) (f1 := d1) (j1 := rd) (j2 := wr)
      preT ramz recCT a0 a1 ne fne
    have ends := final_ends (q := row) (f0 := d0) (f1 := d1) (j1 := rd) (j2 := wr)
      preT ramz recCT ne
    have hdr := final_header (q := row) (f0 := d0) (f1 := d1) (j1 := rd) (j2 := wr)
      ramz recCT row
    rw [show d0 = 2 from Fin.ext e0,show d1 = 3 from Fin.ext e1] at cells
    obtain ⟨reader,writer,only⟩ := endpoints (y := c) st.tables (done.files st.tables).balanced
      cells ends unused (start_refs zero1) (start_refs zero2)
    obtain ⟨live,head,count⟩ := header_reset (j := rd) (k := wr) hdr
    have fresh : field src.cpu.external row 0 = 0 := by
      rw [← (field_frame st.entry row).1,field_used]
      exact unused
    exact ⟨done,.inr ⟨row,ax3.trans success,data,fresh,live,head,count,reader,writer,only⟩,
      fun _ => inheritedPair (c := c) image recCT⟩

end Kernel.Proofs.Direct.ChildCreate
