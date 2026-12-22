import Kernel.Proofs.ProcessFilesOpenEffectCounter
import Kernel.Proofs.ProcessFilesOpenEffectTests
import Kernel.Proofs.ProcessFilesOpenEffectName
import Kernel.Proofs.ProcessFilesOpenSplit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoId inodeAddr_bounds)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records poolWords)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}
  {k : Nat} {x y y0 z u v : View} {i d : Nat} {p : Fin 16} {m : Ram} {rs : Direct.ProcessRun.Regs}

structure Spilled (p : Fin 16) (d : Nat) (y : View) (m : Ram) : Prop where
  parent : memLoad m 0x123fe94 32 = BitVec.ofNat 32 d
  owner : memLoad m 0x123fe8c 32 = Paths.callerUid p y.ram
  mode : memLoad m 0x123fe90 32 = (openModeW y.regs[15]).setWidth 32

omit [Kernel.Proofs.NetworkConfig] in
theorem enterSpilled (dir : x.regs[7].setWidth 32 = BitVec.ofNat 32 d)
    (uid : x.regs[1].setWidth 32 = Paths.callerUid p y.ram) (mode : x.regs[15] = y.regs[15]) :
    Spilled p d y (enterRam x) := by
  refine ⟨(enterSpill x).trans dir,?_,?_⟩
  · change memLoad (enterRam x) 0x123fe8c#64 32 = _
    unfold enterRam spillRam
    rw [read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide),
      read_back _ _ _ (by decide) (by decide),uid]
  · change memLoad (enterRam x) 0x123fe90#64 32 = _
    unfold enterRam spillRam
    rw [read_past _ _ _ _ _ (by decide),read_back _ _ _ (by decide) (by decide),mode]

structure Creation (p : Fin 16) (i : Nat) (y u : View) : Prop where
  tail : MadeTail y u
  flags : u.regs[3] = y.regs[3]
  create : y.regs[3].setWidth 8 &&& 0x40 ≠ 0
  positive : 1 ≤ i
  bound : i < 256
  room : Paths.nextInode y.ram ≠ 0xffffffffffffffff
  allocation : ∃ d m yc n, d < 256 ∧ memLoad y.ram 0x123fee0 32 = BitVec.ofNat 32 d ∧
    Paths.Remove.deniedMask p y.ram d &&& 3 = 0 ∧ Spilled p d y m ∧
    inoId m i = 0 ∧ Frame (fun q : Addr => ¬ Window 0x123fe00 0xe8 q) y.ram m ∧
    OpenCleared m i yc ∧ Frame (Paths.nameOutside i) (openHeadRam yc.ram i) n ∧
    Copied i 0 (openHeadRam yc.ram i) n ∧
    u.ram = memStore n 0x123fee4#64 ((bump i).setWidth 32)

theorem afterAllocPlanP (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches v (view a))
    (pc : v.pc = 0x203dca) (sp : v.regs[4] = 0x123fed0) (bp : v.regs[5] = 0x123ff10) :
    ∃ m, Resume.PlanCost e sig (OpenPhys w e sig b) m k a (fun l c =>
      SegEnd w e sig b k a l c ∧ restricted w c.cpu.external ∧
        ∃ u, ((Signed.ExitE v u ∧ v.regs[0].msb = true) ∨ TailC v u ∧ u.regs[3] = v.regs[3]) ∧ Matches u (view c)) := by
  refine relStepRP (b := b) handler rd kc hm mt (allocTestA (K := Widen ReleaseAll) pc) ?_
  rintro l c u seg hc ⟨up,ur,um⟩ rel
  apply extendP seg
  by_cases neg : v.regs[0].msb
  · rw [ite_eq_left neg] at up
    refine relStepRP (b := b) handler seg.ready seg.kernel hc rel
      (failedA (K := Widen ReleaseAll) up) ?_
    rintro l' c' t seg' hc' ⟨tp,_,_,keep,tm⟩ rel'
    rw [ur,ite_eq_left neg] at tp
    refine ⟨0,.here ⟨seg',hc',t,.inl ⟨⟨tp,?_,?_,tm.trans um⟩,neg⟩,rel'⟩⟩
    · rw [keep 4 (by decide) (by decide),ur]; exact sp
    · rw [keep 0 (by decide) (by decide),ur]
      exact neg
  · rw [ite_eq_right neg] at up
    refine relStepRP (b := b) handler seg.ready seg.kernel hc rel
      (createdA (K := Widen ReleaseAll) release_area up (by rw [ur]; exact bp)) ?_
    rintro l' c' t seg' hc' ⟨tp,t2,t13,keep,tm⟩ rel'
    rw [ur,ite_eq_right neg] at tp
    refine ⟨0,.here ⟨seg',hc',t,.inr ⟨⟨tp,?_,?_,?_,by rw [t2,ur],t13,by rw [tm,um,ur],
      by simpa using neg⟩,by rw [keep 3 (by decide) (by decide),ur]⟩,rel'⟩⟩
    · rw [keep 4 (by decide) (by decide),ur]; exact sp
    · rw [keep 5 (by decide) (by decide),ur]; exact bp
    · rw [keep 14 (by decide) (by decide),ur]

theorem postMemsetPlanP {m : Ram} {i : Nat} {y : View} {b3 b12 b13 b14 b15 : Addr}
    (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches y (view a))
    (h : OpenCleared m i y) (hi : i < 256)
    (saved : OpenSaved m b3 b12 b13 b14 b15 0x123ff10) :
    ∃ cost, Resume.PlanCost e sig (OpenPhys w e sig b) cost k a (fun l c =>
      SegEnd w e sig b k a l c ∧ restricted w c.cpu.external ∧ ∃ v u,
        v.regs[3] = b3 ∧ v.regs[12] = b12 ∧ v.regs[14] = b14 ∧ v.regs[0] = bump i ∧
        Frame (Paths.nameOutside i) (openHeadRam y.ram i) v.ram ∧
        Copied i 0 (openHeadRam y.ram i) v.ram ∧
        ((Signed.ExitE v u ∧ v.regs[0].msb = true) ∨ TailC v u ∧ u.regs[3] = v.regs[3]) ∧ Matches u (view c)) := by
  obtain ⟨cost,n,fr,copied,cert⟩ := copiedName h hi
  refine relStepRP (b := b) handler rd kc hm mt (cert.mono widen_kept) ?_
  rintro l c u seg hc named rel
  apply extendP seg
  have sn : OpenSaved n b3 b12 b13 b14 b15 0x123ff10 :=
    nameSaved hi (headSaved hi (h.keepSaved hi saved)) fr
  refine relStepRP (b := b) handler seg.ready seg.kernel hc rel
    ((named.ret sn).mono widen_kept) ?_
  rintro l' c' v seg' hc' ⟨vp,v0,v4,v3,v12,v13,v14,v15,v5,vm⟩ rel'
  apply extendP seg'
  obtain ⟨m',pl⟩ := afterAllocPlanP (b := b) (k := l') handler seg'.ready seg'.kernel hc' rel' vp v4 v5
  exact ⟨m',pl.weaken fun ⟨s,r,t,out,tm⟩ => ⟨s,r,v,t,v3,v12,v14,v0,by rw [vm]; exact fr,
    by rw [vm]; exact copied,out,tm⟩⟩

theorem absentPlanP (handler : KernelHandler w e sig) (hrd : HighCert.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches y0 (view a))
    (pc : y0.pc = 0x203d55) (hd : d < 256) (sp : y0.regs[4] = 0x123fed0)
    (bp : y0.regs[5] = 0x123ff10) (dir : memLoad y0.ram 0x123fee0 32 = BitVec.ofNat 32 d)
    (procE : y0.regs[14] = Direct.ProcessRun.entryAddr p) :
    ∃ cost, Resume.PlanCost e sig (OpenPhys w e sig b) cost k a (fun l c =>
      SegEnd w e sig b k a l c ∧ restricted w c.cpu.external ∧
        ∃ u, (Signed.LowExit y0 u ∨ ∃ i, Creation p i y0 u) ∧ Matches u (view c)) := by
  refine relStepRP (b := b) handler hrd.toReady kc hm mt (createTest (K := Widen ReleaseAll) pc) ?_
  rintro l1 c1 u1 s1 h1 ⟨p1,a1,k1,m1⟩ r1
  have sp1 : u1.regs[4] = 0x123fed0 := (k1 4 (by decide) (by decide)).trans sp
  by_cases skip : y0.regs[3].setWidth 8 &&& 0x40 = 0
  · have e1 := p1.trans (ite_eq_left skip)
    exact ⟨0,.here ⟨s1,h1,u1,.inl ⟨e1,sp1,by rw [a1]; decide,by rw [m1]; exact Frame.refl _⟩,r1⟩⟩
  have d65 := p1.trans (ite_eq_right skip)
  apply extendP s1
  refine relStepRP (b := b) handler s1.ready s1.kernel h1 r1
    (absentParentA (K := Widen ReleaseAll) hd d65 ((k1 5 (by decide) (by decide)).trans bp)
      (by rw [m1]; exact dir)) ?_
  rintro l2 c2 u2 s2 h2 ⟨p2,si2,k2,r7,m2⟩ r2
  have sp2 : u2.regs[4] = 0x123fed0 := (k2 4 (by decide) (by decide)).trans sp1
  rcases p2 with e2 | d7c
  · exact ⟨0,.here ⟨s2,h2,u2,.inl ⟨e2,sp2,by rw [k2 0 (by decide) (by decide),a1]; decide,
      by rw [m2,m1]; exact Frame.refl _⟩,r2⟩⟩
  apply extendP s2
  refine relStepRP (b := b) handler s2.ready s2.kernel h2 r2
    (parentTest (K := Widen ReleaseAll) hd d7c si2
      ((k2 14 (by decide) (by decide)).trans ((k1 14 (by decide) (by decide)).trans procE))) ?_
  rintro l3 c3 u3 s3 h3 ⟨p3,a3,k3,m3,uid,pass⟩ r3
  have sp3 : u3.regs[4] = 0x123fed0 := (k3 4 (by decide) (by decide)).trans sp2
  have ram3 : u3.ram = y0.ram := m3.trans (m2.trans m1)
  rcases p3 with e3 | dae
  · exact ⟨0,.here ⟨s3,h3,u3,.inl ⟨e3,sp3,by rw [a3]; decide,by rw [ram3]; exact Frame.refl _⟩,r3⟩⟩
  have grant := pass dae
  rw [m2,m1] at grant uid
  have flags : u3.regs[3] = y0.regs[3] := (k3 3 (by decide) (by decide)).trans
    ((k2 3 (by decide) (by decide)).trans (k1 3 (by decide) (by decide)))
  have mode : u3.regs[15] = y0.regs[15] := (k3 15 (by decide) (by decide)).trans
    ((k2 15 (by decide) (by decide)).trans (k1 15 (by decide) (by decide)))
  apply extendP s3
  have bp3 : u3.regs[5] = 0x123ff10 := (k3 5 (by decide) (by decide)).trans
    ((k2 5 (by decide) (by decide)).trans ((k1 5 (by decide) (by decide)).trans bp))
  have d3 : u3.regs[7].setWidth 32 = BitVec.ofNat 32 d := by
    rw [k3 7 (by decide) (by decide)]; exact r7
  have p14 : u3.regs[14] = y0.regs[14] := (k3 14 (by decide) (by decide)).trans
    ((k2 14 (by decide) (by decide)).trans (k1 14 (by decide) (by decide)))
  have p2' : u3.regs[2] = y0.regs[2] := (k3 2 (by decide) (by decide)).trans
    ((k2 2 (by decide) (by decide)).trans (k1 2 (by decide) (by decide)))
  refine relStepRP (b := b) handler s3.ready s3.kernel h3 r3
    (enterCount (K := Widen ReleaseAll) release_area dae sp3) ?_
  rintro l4 c4 u4 s4 h4 ⟨ent,counter⟩ r4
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
  rcases ent.pc with c5b | b8f
  · apply extendP s4
    obtain ⟨m',pl⟩ := Signed.enospcPlanP (b := b) (k := l4) handler s4.ready s4.kernel h4 r4 c5b ent.sp savedE
    refine ⟨m',pl.weaken fun ⟨s,r,v,t,_,_,v0,vm,out,tm⟩ => ⟨s,r,t,?_,tm⟩⟩
    rcases out with ⟨ex,_⟩ | tc
    · exact .inl ⟨ex.pc,ex.sp,ex.value,by rw [ex.ram,vm]; exact lowE⟩
    · exact absurd tc.ok (by rw [v0,ent.ax]; decide)
  have room : Paths.nextInode y0.ram ≠ 0xffffffffffffffff := by
    have kept : Paths.nextInode u4.ram = Paths.nextInode y0.ram := by
      refine lowE.load (a := 0x4292e0) (n := 64) ⟨by decide,by decide,?_⟩
      intro q lo high hit
      simp only [BitVec.reduceToNat] at lo high
      unfold Window at hit
      omega
    exact fun full => counter b8f (kept.trans full)
  apply extendP s4
  refine relStepRP (b := b) handler s4.ready s4.kernel h4 r4
    (scanStartA (K := Widen ReleaseAll) b8f ent.sp ent.bp ent.name) ?_
  rintro l5 c5 u5 s5 h5 ⟨p5,hs5⟩ r5
  apply extendP s5
  obtain ⟨m6,scan⟩ := Signed.scanPlanP (m := u4.ram) (b := b) handler 255 1 c5 l5 u5 rfl (Nat.le_refl _)
    (by decide) s5.ready s5.kernel h5 r5 hs5 p5
  obtain ⟨m7,total⟩ := RunGuardCold.Cost.bindVariable scan
    (S := fun l c => SegEnd w e sig b l5 c5 l c ∧ restricted w c.cpu.external ∧
      ∃ u, (Signed.LowExit y0 u ∨ ∃ i, Creation p i y0 u) ∧ Matches u (view c)) (by
    rintro l6 c6 ⟨s6,h6,u6,out6,r6⟩
    apply extendP s6
    rcases out6 with ⟨bb7,i,pos,hi,hsc,bx,zr,free⟩ | ⟨c54,hsc⟩
    · refine relStepRP (b := b) handler s6.ready s6.kernel h6 r6
        (clearCallA (K := Widen ReleaseAll) release_area hsc bb7 bx zr hi) ?_
      rintro l7 c7 u7 s7 h7 fill r7'
      apply extendP s7
      have hrd7 : HighCert.Ready w e c7 := Paths.pathHighReady hrd
        ((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7)
      obtain ⟨m8,mem⟩ := memsetPlanP (b := b) (k := l7) handler hrd7 s7.kernel h7 fill r7' hi
      obtain ⟨m9,tot⟩ := RunGuardCold.Cost.bindVariable mem
        (S := fun l c => SegEnd w e sig b l7 c7 l c ∧ restricted w c.cpu.external ∧
          ∃ u, (Signed.LowExit y0 u ∨ ∃ i, Creation p i y0 u) ∧ Matches u (view c)) (by
        rintro l8 c8 ⟨s8,h8,yc,cl,r8⟩
        apply extendP s8
        obtain ⟨m10,post⟩ := postMemsetPlanP (b := b) (k := l8) handler s8.ready s8.kernel h8 r8
          cl hi savedE
        refine ⟨m10,post.weaken fun ⟨s,r,v,t,v3,v12,v14,v0,vfr,copied,out,tm⟩ => ⟨s,r,t,?_,tm⟩⟩
        rcases out with ⟨_,neg⟩ | ⟨tc,bx⟩
        · exact absurd neg (by rw [v0,smallBump hi]; decide)
        · have mr : t.ram = memStore v.ram 0x123fee4#64 ((bump i).setWidth 32) := by
            rw [tc.ram,v0]
          have tail : MadeTail y0 t := ⟨tc.pc,tc.sp,tc.bp,by rw [tc.proc,v14,p14],
            by rw [tc.fd,v12,p2'],tc.created,i,u4.ram,yc,v.ram,pos,hi,free,lowE,parE,cl,vfr,mr⟩
          exact .inr ⟨i,tail,bx.trans (v3.trans flags),skip,pos,hi,room,d,u4.ram,yc,v.ram,
            hd,dir,grant,by rw [ent.ram]; exact enterSpilled d3 uid mode,free,lowE,cl,vfr,copied,mr⟩)
      exact ⟨m8+m9,tot⟩
    · refine relStepRP (b := b) handler s6.ready s6.kernel h6 r6
        (enospcA (K := Widen ReleaseAll) c54) ?_
      rintro l7 c7 u7 s7 h7 ⟨p7,a7,k7,m7'⟩ r7'
      apply extendP s7
      have savedS : OpenSaved u7.ram u3.regs[3] u3.regs[2] u3.regs[13] u3.regs[14] u3.regs[15]
          0x123ff10 := by rw [m7',hsc.ram]; exact savedE
      obtain ⟨m',pl⟩ := Signed.enospcPlanP (b := b) (k := l7) handler s7.ready s7.kernel h7 r7' p7
        ((k7 4 (by decide) (by decide)).trans hsc.sp) savedS
      refine ⟨m',pl.weaken fun ⟨s,r,v,t,_,_,v0,vm,out,tm⟩ => ⟨s,r,t,?_,tm⟩⟩
      rcases out with ⟨ex,_⟩ | tc
      · exact .inl ⟨ex.pc,ex.sp,ex.value,by rw [ex.ram,vm,m7',hsc.ram]; exact lowE⟩
      · exact absurd tc.ok (by rw [v0,a7]; decide))
  exact ⟨m6+m7,total⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
