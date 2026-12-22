import Kernel.Proofs.ProcessOutOpenPublish
import Kernel.Proofs.ProcessOutOpenClear
import Kernel.Proofs.ProcessFilesPermissions

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel SlotModel.FsRun SlotModel.FsRun.SysOpen
open RunGuardCold.Fresh (SegEnd)
open NetRun.DenialVisit (Widen)
open Registry.PC.Avoid (OtherCert)
open SlotModel.FsRun.Paths (callerUid)
open SlotModel.FsRun.Paths.Remove (deniedMask)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}
  {k : Nat} {y y0 z : View} {d : Nat} {p : Fin 16} {m : Ram} {rs : Direct.ProcessRun.Regs}

def ParentTest : Prop :=
  ∀ {K : Addr → Prop} {x : View} {d : Nat}, d < 256 → ∀ {p : Fin 16},
    x.pc = 0x203d7c → x.regs[6] = BitVec.ofNat 64 (8296*d) →
    x.regs[14] = Direct.ProcessRun.entryAddr p →
    OtherCert K 10 x (fun y => (y.pc = 0x203efe ∨ y.pc = 0x203dae) ∧
      y.regs[0] = 0xfffffffffffffff3 ∧ KeepsRegs [0,1,8] x.regs y.regs ∧ y.ram = x.ram ∧
      y.regs[1].setWidth 32 = callerUid p x.ram ∧
      (y.pc = 0x203dae → deniedMask p x.ram d &&& 3 = 0))

def Created (y u : View) : Prop :=
  MadeTail y u ∧ ∀ i, i < 256 → memLoad u.ram 0x123fee4 32 = BitVec.ofNat 32 i →
    3 ≤ (inoParent u.ram i).toNat

theorem absentPlan (clear : ClearPrefix) (permission : ParentTest)
    (handler : KernelHandler w e sig) (hrd : SlotModel.HighCert.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches y0 (view a))
    (pc : y0.pc = 0x203d55) (hd : d < 256) (sp : y0.regs[4] = 0x123fed0)
    (bp : y0.regs[5] = 0x123ff10) (dir : memLoad y0.ram 0x123fee0 32 = BitVec.ofNat 32 d)
    (procE : y0.regs[14] = Direct.ProcessRun.entryAddr p)
    (rt : Direct.FsRun.RuntimeTables w y0.ram) (uid : callerUid p y0.ram ≠ 0) :
    ∃ cost, Resume.PlanCost e sig Step cost k a (fun l c =>
      SegEnd w e sig b k a l c ∧ restricted w c.cpu.external ∧
        ∃ u, (LowExit y0 u ∨ Created y0 u) ∧ Matches u (view c)) := by
  refine OpenVisit.relStepRP (b := b) handler hrd.toReady kc hm mt (absentCreatA (K := Widen Release) pc) ?_
  rintro l1 c1 u1 s1 h1 ⟨p1,a1,k1,m1⟩ r1
  have sp1 : u1.regs[4] = 0x123fed0 := (k1 4 (by decide) (by decide)).trans sp
  rcases p1 with e1 | d65
  · exact ⟨0,.here ⟨s1,h1,u1,.inl ⟨e1,sp1,by rw [a1]; decide,by rw [m1]; exact Frame.refl _⟩,r1⟩⟩
  apply prepend s1
  refine OpenVisit.relStepRP (b := b) handler s1.ready s1.kernel h1 r1
    (absentParentA (K := Widen Release) hd d65 ((k1 5 (by decide) (by decide)).trans bp)
      (by rw [m1]; exact dir)) ?_
  rintro l2 c2 u2 s2 h2 ⟨p2,si2,k2,r7,m2⟩ r2
  have sp2 : u2.regs[4] = 0x123fed0 := (k2 4 (by decide) (by decide)).trans sp1
  rcases p2 with e2 | d7c
  · exact ⟨0,.here ⟨s2,h2,u2,.inl ⟨e2,sp2,by rw [k2 0 (by decide) (by decide),a1]; decide,
      by rw [m2,m1]; exact Frame.refl _⟩,r2⟩⟩
  apply prepend s2
  refine OpenVisit.relStepRP (b := b) handler s2.ready s2.kernel h2 r2
    (permission (K := Widen Release) hd d7c si2
      ((k2 14 (by decide) (by decide)).trans ((k1 14 (by decide) (by decide)).trans procE))) ?_
  rintro l3 c3 u3 s3 h3 ⟨p3,a3,k3,m3,_,grant⟩ r3
  have sp3 : u3.regs[4] = 0x123fed0 := (k3 4 (by decide) (by decide)).trans sp2
  have ram3 : u3.ram = y0.ram := m3.trans (m2.trans m1)
  rcases p3 with e3 | dae
  · exact ⟨0,.here ⟨s3,h3,u3,.inl ⟨e3,sp3,by rw [a3]; decide,by rw [ram3]; exact Frame.refl _⟩,r3⟩⟩
  have lowD : 3 ≤ d := by
    have pass := grant dae
    rw [m2,m1] at pass
    exact ProcessFiles.moveBound rt.boot.key uid pass
  apply prepend s3
  have bp3 : u3.regs[5] = 0x123ff10 := (k3 5 (by decide) (by decide)).trans
    ((k2 5 (by decide) (by decide)).trans ((k1 5 (by decide) (by decide)).trans bp))
  have d3 : u3.regs[7].setWidth 32 = BitVec.ofNat 32 d := by
    rw [k3 7 (by decide) (by decide)]; exact r7
  have p14 : u3.regs[14] = y0.regs[14] := (k3 14 (by decide) (by decide)).trans
    ((k2 14 (by decide) (by decide)).trans (k1 14 (by decide) (by decide)))
  have p2' : u3.regs[2] = y0.regs[2] := (k3 2 (by decide) (by decide)).trans
    ((k2 2 (by decide) (by decide)).trans (k1 2 (by decide) (by decide)))
  refine OpenVisit.relStepRP (b := b) handler s3.ready s3.kernel h3 r3
    (inodeEnterA (K := Widen Release) OpenVisit.area dae sp3) ?_
  rintro l4 c4 u4 s4 h4 ent r4
  have savedE : OpenSaved u4.ram u3.regs[3] u3.regs[2] u3.regs[13] u3.regs[14] u3.regs[15]
      0x123ff10 := by
    rw [ent.ram]
    have := enterRam_saved u3
    rwa [bp3] at this
  have lowE : Frame (fun q : Addr => ¬ Window 0x123fe00 0xe8 q) y0.ram u4.ram := by
    rw [ent.ram,← ram3]
    exact enterFrame u3
  have parE : (memLoad u4.ram 0x123fe94#64 32).toNat < 256 := by
    rw [ent.ram,enterSpill,d3,BitVec.toNat_ofNat]
    omega
  have safe : 3 ≤ (memLoad u4.ram 0x123fe94#64 32).toNat := by
    rw [ent.ram,enterSpill,d3,BitVec.toNat_ofNat]
    omega
  have rtM : Direct.FsRun.RuntimeTables w u4.ram := by
    refine rt.frame (lowE.mono ?_)
    intro q hq hit
    unfold Direct.FsRun.Records at hq
    unfold Window at hit
    omega
  rcases ent.pc with c5b | b8f
  · apply prepend s4
    obtain ⟨m',pl⟩ := Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.enospcPlanP (b := b) (k := l4) handler s4.ready s4.kernel h4 r4 c5b ent.sp savedE
    refine ⟨m',pl.weaken fun ⟨s,r,v,t,_,_,v0,vm,out,tm⟩ => ⟨s,r,t,?_,tm⟩⟩
    rcases out with ⟨ex,_⟩ | tc
    · exact .inl ⟨ex.pc,ex.sp,ex.value,by rw [ex.ram,vm]; exact lowE⟩
    · exact absurd tc.ok (by rw [v0,ent.ax]; decide)
  apply prepend s4
  refine OpenVisit.relStepRP (b := b) handler s4.ready s4.kernel h4 r4
    (scanStartA (K := Widen Release) b8f ent.sp ent.bp ent.name) ?_
  rintro l5 c5 u5 s5 h5 ⟨p5,hs5⟩ r5
  apply prepend s5
  obtain ⟨m6,scan⟩ := Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.scanPlanP (m := u4.ram) (b := b) handler 255 1 c5 l5 u5 rfl (Nat.le_refl _)
    (by decide) s5.ready s5.kernel h5 r5 hs5 p5
  obtain ⟨m7,total⟩ := RunGuardCold.Cost.bindVariable scan
    (S := fun l c => SegEnd w e sig b l5 c5 l c ∧ restricted w c.cpu.external ∧
      ∃ u, (LowExit y0 u ∨ Created y0 u) ∧ Matches u (view c)) (by
    rintro l6 c6 ⟨s6,h6,u6,out6,r6⟩
    apply prepend s6
    rcases out6 with ⟨bb7,i,pos,hi,hsc,bx,zr,free⟩ | ⟨c54,hsc⟩
    · refine OpenVisit.relStepRP (b := b) handler s6.ready s6.kernel h6 r6
        (clearCallA (K := Widen Release) OpenVisit.area hsc bb7 bx zr hi) ?_
      rintro l7 c7 u7 s7 h7 fill r7'
      apply prepend s7
      have hrd7 : SlotModel.HighCert.Ready w e c7 := Paths.pathHighReady hrd
        ((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7)
      have lo : 4 ≤ i := rtM.dir.fresh rtM.boot.key (by omega) free
      have mem := clearPlan (b := b) (k := l7) clear handler hrd7 s7.kernel h7 fill r7' lo hi free
      obtain ⟨m9,tot⟩ := RunGuardCold.Cost.bindVariable mem
        (S := fun l c => SegEnd w e sig b l7 c7 l c ∧ restricted w c.cpu.external ∧
          ∃ u, (LowExit y0 u ∨ Created y0 u) ∧ Matches u (view c)) (by
        rintro l8 c8 ⟨s8,h8,yc,cl,r8⟩
        apply prepend s8
        obtain ⟨m10,post⟩ := publishPlan (b := b) (k := l8) handler s8.ready s8.kernel h8 r8
          cl lo hi safe savedE
        refine ⟨m10,post.weaken fun ⟨s,r,v,t,v12,v14,v0,vfr,out,tm⟩ => ⟨s,r,t,?_,tm⟩⟩
        rcases out with ⟨_,neg⟩ | tc
        · exact absurd neg (by rw [v0,smallBump hi]; decide)
        · refine .inr ⟨⟨tc.pc,tc.sp,tc.bp,by rw [tc.proc,v14,p14],by rw [tc.fd,v12,p2'],
            tc.created,i,u4.ram,yc,v.ram,pos,hi,free,lowE,parE,cl,vfr,?_⟩,?_⟩
          · rw [tc.ram,v0]
          · intro j hj savedIdx
            rw [tc.ram,v0] at savedIdx
            have read := read_back v.ram 0x123fee4#64 ((bump i).setWidth 32)
              (by decide) (by decide)
            have ij : i = j := by
              have eq := congrArg BitVec.toNat (read.symm.trans savedIdx)
              simp only [bump,BitVec.toNat_setWidth,BitVec.toNat_ofNat] at eq
              omega
            subst j
            have bounds := inodeAddr_bounds hi
            have off : (inodeAddr i + 24).toNat = (inodeAddr i).toNat + 24 :=
              fieldAddr_toNat hi (c := 24) (by decide)
            have parent : inoParent t.ram i = inoParent v.ram i := by
              rw [tc.ram]
              unfold inoParent
              apply read_past
              unfold Separate
              simp only [BitVec.reduceToNat]
              omega
            rw [parent,cl.parent hi vfr]
            exact safe)
      exact ⟨Direct.Fill.cost 8296+m9,tot⟩
    · refine OpenVisit.relStepRP (b := b) handler s6.ready s6.kernel h6 r6
        (enospcA (K := Widen Release) c54) ?_
      rintro l7 c7 u7 s7 h7 ⟨p7,a7,k7,m7'⟩ r7'
      apply prepend s7
      have savedS : OpenSaved u7.ram u3.regs[3] u3.regs[2] u3.regs[13] u3.regs[14] u3.regs[15]
          0x123ff10 := by rw [m7',hsc.ram]; exact savedE
      obtain ⟨m',pl⟩ := Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.enospcPlanP (b := b) (k := l7) handler s7.ready s7.kernel h7 r7' p7
        ((k7 4 (by decide) (by decide)).trans hsc.sp) savedS
      refine ⟨m',pl.weaken fun ⟨s,r,v,t,_,_,v0,vm,out,tm⟩ => ⟨s,r,t,?_,tm⟩⟩
      rcases out with ⟨ex,_⟩ | tc
      · exact .inl ⟨ex.pc,ex.sp,ex.value,by rw [ex.ram,vm,m7',hsc.ram]; exact lowE⟩
      · exact absurd tc.ok (by rw [v0,a7]; decide))
  exact ⟨m6+m7,total⟩

theorem splitPlan (clear : ClearPrefix) (permission : ParentTest)
    (handler : KernelHandler w e sig) (hrd : SlotModel.HighCert.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches y (view a))
    (res : OpenResolved rs m z) (h : AtSplit rs p z y)
    (proc : rs[7] = Direct.ProcessRun.entryAddr p)
    (rt : Direct.FsRun.RuntimeTables w z.ram)
    (uid : memLoad z.ram (Direct.ProcessRun.entryAddr p + 700) 32 ≠ 0) :
    ∃ cost, Resume.PlanCost e sig Step cost k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ u, (HeadExit rs z u ∨ (∃ i, i < 256 ∧ memLoad y.ram 0x123fee4 32 = BitVec.ofNat 32 i ∧ TailE p i y u) ∨
        Created y u) ∧ Matches u (view c)) := by
  have ok := res.success h.ok
  have dirW : memLoad y.ram 0x123fee0 32 = memLoad z.ram 0x123fee0 32 := by
    rw [h.ram]
    simp (disch := first | decide | (unfold Separate; simp only [BitVec.reduceToNat]; omega)) only
      [read_past]
  have inoW : memLoad y.ram 0x123fee4 32 = memLoad z.ram 0x123fee4 32 := by
    rw [h.ram]
    simp (disch := first | decide | (unfold Separate; simp only [BitVec.reduceToNat]; omega)) only
      [read_past]
  have procE : y.regs[14] = Direct.ProcessRun.entryAddr p := h.caller.trans proc
  have pc := h.pc
  rw [← h.ram] at pc
  by_cases ab : (memLoad y.ram 0x123fee4 32).setWidth 64 = 0xffffffff
  · rw [ite_eq_left ab] at pc
    have rtY : Direct.FsRun.RuntimeTables w y.ram := by
      refine rt.frame ((splitStores h).mono ?_)
      intro q hq hit
      unfold Direct.FsRun.Records at hq
      unfold Window at hit
      omega
    have uidY : memLoad y.ram (Direct.ProcessRun.entryAddr p + 700) 32 ≠ 0 := by
      rw [uidKept (splitFrame h)]
      exact uid
    obtain ⟨cost,pl⟩ := OpenVisit.absentPlan (b := b) (k := k) clear permission handler hrd kc hm mt pc
      (d := (memLoad y.ram 0x123fee0 32).toNat) (by rw [dirW]; exact ok.1) h.sp h.bp
      (word_ofNat _) procE rtY uidY
    obtain ⟨m',total⟩ := RunGuardCold.Cost.bindVariable pl
      (S := fun l c => SegEnd w e sig b k a l c ∧ ∃ u, (HeadExit rs z u ∨
        (∃ i, i < 256 ∧ memLoad y.ram 0x123fee4 32 = BitVec.ofNat 32 i ∧ TailE p i y u) ∨ Created y u) ∧ Matches u (view c)) (by
      rintro l c ⟨s,_,u,out,um⟩
      rcases out with lx | made
      · apply prepend s
        refine OpenVisit.relStepP (b := b) handler s.ready s.kernel um
          (Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.splitExit res h lx.pc lx.sp lx.value lx.ram) ?_
        rintro l' c' t s' ex tm
        exact ⟨0,.here ⟨s',t,.inl ex,tm⟩⟩
      · exact ⟨0,.here ⟨s,u,.inr (.inr made),um⟩⟩)
    exact ⟨cost+m',total⟩
  · rw [ite_eq_right ab] at pc
    have hi : (memLoad y.ram 0x123fee4 32).toNat < 256 := by
      rcases ok.2 with lt | none
      · rw [inoW]; exact lt
      · rw [inoW,none] at ab
        exact absurd (by decide) ab
    have cx : y.regs[1] = (BitVec.ofNat 32 (memLoad y.ram 0x123fee4 32).toNat).setWidth 64 := by
      rw [h.idx,← word_ofNat]
    obtain ⟨cost,pl⟩ := Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.existsPlanP (b := b) (k := k) handler hrd.toReady kc mt hi pc cx procE
      h.sp h.bp
    obtain ⟨m',total⟩ := RunGuardCold.Cost.bindVariable pl
      (S := fun l c => SegEnd w e sig b k a l c ∧ ∃ u, (HeadExit rs z u ∨
        (∃ i, i < 256 ∧ memLoad y.ram 0x123fee4 32 = BitVec.ofNat 32 i ∧ TailE p i y u) ∨ Created y u) ∧ Matches u (view c)) (by
      rintro l c ⟨s,u,out,um⟩
      rcases out with ex | tail
      · apply prepend s
        refine OpenVisit.relStepP (b := b) handler s.ready s.kernel um
          (Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.splitExit res h ex.pc ex.sp ex.value (by rw [ex.ram]; exact Frame.refl _)) ?_
        rintro l' c' t s' hx tm
        exact ⟨0,.here ⟨s',t,.inl hx,tm⟩⟩
      · exact ⟨0,.here ⟨s,u,.inr (.inl ⟨_,hi,word_ofNat _,tail⟩),um⟩⟩)
    exact ⟨cost+m',total⟩

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit
