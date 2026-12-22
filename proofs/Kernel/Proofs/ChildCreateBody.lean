import Kernel.Proofs.ChildCreateInstall

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold.Fresh
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c0 src : PlatformState} {l l0 : Nat} {U : Fin 4 → Prop} {x u : View}

theorem scans (st : Start w src h x)
    (accepted : Writable h.cpu.external 1 x.regs[6]) (ctx : Pipe2Ctx w e 1 a h x)
    (tabA : Frame FsRun.TableBytes a.cpu.external h.cpu.external)
    (hU : ∀ r, U r → SlotModel.FsRecovery.Close.UsedAt a.cpu.external r)
    (mid : Pipe2Mid U w e sig b 1 l h x u l0 c0) {z : View} (mz : Matches z (view c0))
    (array : z.regs[3] = x.regs[6]) (flags : z.regs[15] = 0)
    (pc : z.pc = 0x202d18) (sp : z.regs[4] = 0x123fed0) (bp : z.regs[5] = 0x123ff10)
    (r14 : z.regs[14] = KernelObjects.FdPipe.procAddr 1) :
    ∃ m, Resume.PlanCost e sig (Pipe2Tick U w e sig b) m l0 c0
      (fun l2 c => Done src U w e sig b l h x l2 c) := by
  obtain ⟨n1,cert1⟩ := SlotModel.FsRun.Pipe2.scansA (U := U) pc r14
  refine (RunGuardCold.Cost.bindVariable (S := fun l2 c => Done src U w e sig b l h x l2 c)
    (Pipe2Seg.follow (b := b) (l := l0) ctx.he mid.seg.ready mid.seg.kernel mz cert1) ?_).elim fun _ pl => ⟨_,pl⟩
  rintro l1 c1 ⟨seg1,ys,sd,m1⟩
  have kz (t : Nat) (ht : t < 32) (n0 : t ≠ 0) (n1 : t ≠ 1) (n12 : t ≠ 12) : ys.regs[t] = z.regs[t] :=
    sd.keep t ht (by simp [n0,n1,n12])
  have back : Frame Inputs (view c0).ram ys.ram := by
    rw [sd.ram]
    exact inputs_back mz.mem fun _ hq => hq
  have mid1 : Pipe2Mid U w e sig b 1 l h x u l1 c1 :=
    ⟨mid.seg.trans seg1,(mid.keep.trans (back.mono fun _ hq => hq.1)).trans (m1.mem.mono fun _ hq => hq.1),
      (mid.recs.trans (back.mono fun _ hq => FsRun.Records.input hq)).trans
        (m1.mem.mono fun _ hq => FsRun.Records.input hq),
      words_inputs (words_inputs mid.words back) m1.mem,mid.saves⟩
  have sp1 : ys.regs[4] = 0x123fed0 :=
    (kz 4 (by decide) (by decide) (by decide) (by decide)).trans sp
  rcases sd.result with ⟨pc1,ax1⟩ | ⟨f0,f1,lt,hf1,pc1,ax1,r12,first,second⟩
  · exact errorReturn st ctx mid1 m1 pc1 sp1 (.inr (.inr (ax1.trans (by decide))))
  · exact install st accepted ((kz 3 (by decide) (by decide) (by decide) (by decide)).trans array)
      ((kz 15 (by decide) (by decide) (by decide) (by decide)).trans flags)
      ctx tabA hU mid1 m1 pc1 sp1
      ((kz 5 (by decide) (by decide) (by decide) (by decide)).trans bp)
      ((kz 14 (by decide) (by decide) (by decide) (by decide)).trans r14) lt hf1 ax1 r12
      (by rw [sd.ram]; exact first) (by rw [sd.ram]; exact second)

theorem checkAccess (st : Start w src h x)
    (pointer : (view c0).regs[6] = x.regs[6]) (array : (view c0).regs[3] = x.regs[6])
    (flags : (view c0).regs[15] = 0)
    (ctx : Pipe2Ctx w e 1 a h x)
    (tabA : Frame FsRun.TableBytes a.cpu.external h.cpu.external)
    (hU : ∀ r, U r → SlotModel.FsRecovery.Close.UsedAt a.cpu.external r)
    (mid : Pipe2Mid U w e sig b 1 l h x u l0 c0)
    (at0 : SlotModel.FsRun.Pipe2.AtAccess 1 (view c0)) (bp : (view c0).regs[5] = 0x123ff10)
    (r14 : (view c0).regs[14] = KernelObjects.FdPipe.procAddr 1) :
    ∃ m, Resume.PlanCost e sig (Pipe2Tick U w e sig b) m l0 c0
      (fun l2 c => Done src U w e sig b l h x l2 c) := by
  obtain ⟨ready,hm,root,_,_⟩ := ctx.at mid.seg mid.keep
  by_cases acc : SlotModel.FsRun.Pipe2.access 1 (view c0).ram (view c0) = 0
  · obtain ⟨n1,cert1⟩ := SlotModel.FsRun.Pipe2.accessK at0 (Frame.refl (view c0).ram)
    refine (RunGuardCold.Cost.bindVariable (S := fun l2 c => Done src U w e sig b l h x l2 c) (Pipe2Seg.widen (U := U)
      (pipe2StackSeg (b := b) (l := l0) (i := 1) ctx.he ctx.hw ready mid.seg.kernel hm root cert1)) ?_).elim fun _ pl => ⟨_,pl⟩
    rintro l1 c1 ⟨seg1,z,tz,memz,pcz,regsz⟩
    let z' : View := ⟨z.pc,z.regs,(view c1).flags,z.ram⟩
    have mz : Matches z' (view c1) := ⟨pcz,regsz,rfl,memz⟩
    have kz (t : Nat) (ht : t < 32) (n0 : t ≠ 0) (n1 : t ≠ 1) (n2 : t ≠ 2) (n4 : t ≠ 4) (n6 : t ≠ 6)
        (n7 : t ≠ 7) (n8 : t ≠ 8) (n9 : t ≠ 9) : z.regs[t] = (view c0).regs[t] :=
      tz.regs t ht (by simp [n0,n1,n2,n4,n6,n7,n8,n9])
    have fr : Frame (fun p => ¬ Window 0x123fec0 16 p) (view c0).ram z.ram := tz.frame
    have mid1 : Pipe2Mid U w e sig b 1 l h x u l1 c1 :=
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
    have accepted := writable acc pointer mid.keep
    have bx : z'.regs[3] = x.regs[6] :=
      (kz 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans array
    have noFlag : z'.regs[15] = 0 :=
      (kz 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans flags
    exact scans st accepted ctx tabA hU mid1 mz bx noFlag pcz' tz.sp
      ((kz 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans bp)
      ((kz 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans r14)
  · obtain ⟨n1,cert1⟩ := SlotModel.FsRun.Pipe2.accessFailK at0 mid.words acc
    refine ⟨n1,(Pipe2Seg.widen (U := U) (pipe2StackSeg (b := b) (l := l0) (i := 1) ctx.he ctx.hw
      ready mid.seg.kernel hm root cert1)).weaken ?_⟩
    rintro l2 c ⟨seg2,z,⟨t,v,tt,keep4,ramv,ret⟩,mem,pcz,regsz⟩
    have zr (k : Nat) (hk : k < 32) : (view c).regs[k] = z.regs[k] := by rw [regsz]
    have fr : Frame (fun p => ¬ Window 0x123fec0 16 p) (view c0).ram z.ram := by
      rw [ret.mem,ramv]
      exact tt.frame
    have keepC : Frame (Pipe2Keep 1) c0.cpu.external c.cpu.external :=
      (fr.mono fun p hp => keep_window (by decide) (by decide) p hp).trans (mem.mono fun _ hq => hq.1)
    have recC : Frame FsRun.Records c0.cpu.external c.cpu.external :=
      (fr.mono fun p hp => records_window (by decide) p hp).trans
        (mem.mono fun _ hq => FsRun.Records.input hq)
    have ax : (view c).regs[0] = 0xfffffffffffffff2 := by
      rw [zr 0 (by decide),ret.regs 0 (by decide) (by decide),keep4 0 (by decide) (by decide)]
      exact tt.ax
    refine ⟨?_,st.failed (mid.recs.trans recC) (.inr (.inl ax))⟩
    refine ⟨mid.seg.trans seg2,pcz.trans ret.pc,(zr 4 (by decide)).trans (ret.sp.trans (by decide)),
      ?_,?_,mid.keep.trans keepC,fun rt => rt.frame (mid.recs.trans recC),.inr (.inl ax),
      .inl (FsRun.TableBytes.channels ((mid.recs.trans recC).mono fun _ => FsRun.TableBytes.records))⟩
    · rw [zr 3 (by decide),ret.bx]
      exact mid.saves 3 (by decide) (by decide)
    · rw [zr 15 (by decide),ret.r15]
      exact mid.saves 15 (by decide) (by decide)

theorem body (st : Start w src h x) (ctx : Pipe2Ctx w e 1 a h x)
    (tabA : Frame FsRun.TableBytes a.cpu.external h.cpu.external)
    (hU : ∀ r, U r → SlotModel.FsRecovery.Close.UsedAt a.cpu.external r) :
    ∃ m, Resume.PlanCost e sig (Pipe2Tick U w e sig b) m l h
      (fun l2 c => Done src U w e sig b l h x l2 c) := by
  have mt := ctx.entry
  have entryK : Frame (Pipe2Keep 1) h.cpu.external x.ram := inputs_back mt.mem fun _ hq => hq.1
  have entryR : Frame FsRun.Records h.cpu.external x.ram :=
    inputs_back mt.mem fun _ hq => FsRun.Records.input hq
  by_cases good : SlotModel.FsRun.Pipe2.flagsOk x
  · have cert := front ctx.pc ctx.sp ctx.ret good
    refine (RunGuardCold.Cost.bindVariable (S := fun l2 c => Done src U w e sig b l h x l2 c)
      (Pipe2Seg.followAll (U := U) (b := b) (l := l) ctx.he ctx.rd ctx.kc mt cert) ?_).elim fun _ pl => ⟨_,pl⟩
    rintro l1 c1 ⟨seg1,y,⟨fy,arr⟩,m1⟩
    obtain ⟨u,saves,ramu,ramy,words⟩ := fy.saves
    have yr (t : Nat) (ht : t < 32) : (view c1).regs[t] = y.regs[t] := by rw [m1.regs]
    have keepY : Frame (Pipe2Keep 1) x.ram y.ram := by
      rw [ramy,← ramu]
      exact keep_saved u
    have recY : Frame FsRun.Records x.ram y.ram := by
      rw [ramy,← ramu]
      exact records_saved u
    have mid1 : Pipe2Mid U w e sig b 1 l h x u l1 c1 :=
      ⟨seg1,(entryK.trans keepY).trans (m1.mem.mono fun _ hq => hq.1),
        (entryR.trans recY).trans (m1.mem.mono fun _ hq => FsRun.Records.input hq),
        words_inputs words m1.mem,saves⟩
    obtain ⟨_,_,_,io1,_⟩ := ctx.at mid1.seg mid1.keep
    have at1 : SlotModel.FsRun.Pipe2.AtAccess 1 (view c1) :=
      ⟨m1.pc.trans fy.pc,(yr 4 (by decide)).trans fy.sp,
        (yr 7 (by decide)).trans (fy.arg.trans ctx.proc),(yr 2 (by decide)).trans fy.len,
        (yr 1 (by decide)).trans fy.mode,io1.data⟩
    exact checkAccess st ((yr 6 (by decide)).trans arr) ((yr 3 (by decide)).trans fy.array)
      ((yr 15 (by decide)).trans (fy.flags.trans st.flags))
      ctx tabA hU mid1 at1 ((yr 5 (by decide)).trans fy.bp)
      ((yr 14 (by decide)).trans (fy.proc.trans (ctx.proc.trans (SlotModel.FsRun.Pipe2.proc_eq 1).symm)))
  · have cert := SlotModel.FsRun.Pipe2.flagsBad ctx.pc ctx.sp ctx.ret good
    refine ⟨4,(Pipe2Seg.followAll (U := U) (b := b) (l := l) ctx.he ctx.rd ctx.kc mt cert).weaken ?_⟩
    rintro l1 c ⟨seg1,y,⟨py,sy,ay,ky,ry⟩,m1⟩
    have yr (t : Nat) (ht : t < 32) : (view c).regs[t] = y.regs[t] := by rw [m1.regs]
    have same : Frame Inputs x.ram y.ram := by rw [ry]; exact Frame.refl _
    have keepC : Frame (Pipe2Keep 1) h.cpu.external c.cpu.external :=
      (entryK.trans (same.mono fun _ hq => hq.1)).trans (m1.mem.mono fun _ hq => hq.1)
    have recC : Frame FsRun.Records h.cpu.external c.cpu.external :=
      (entryR.trans (same.mono fun _ hq => FsRun.Records.input hq)).trans
        (m1.mem.mono fun _ hq => FsRun.Records.input hq)
    refine ⟨?_,st.failed recC (.inl ((yr 0 (by decide)).trans ay))⟩
    refine ⟨seg1,m1.pc.trans py,(yr 4 (by decide)).trans sy,
      (yr 3 (by decide)).trans (ky 3 (by decide) (by decide)),
      (yr 15 (by decide)).trans (ky 15 (by decide) (by decide)),keepC,fun rt => rt.frame recC,
      .inl ((yr 0 (by decide)).trans ay),
      .inl (FsRun.TableBytes.channels (recC.mono fun _ => FsRun.TableBytes.records))⟩

end Kernel.Proofs.Direct.ChildCreate
