import Kernel.Proofs.FsSyscallOpenQueueTick
import Kernel.Proofs.FsSyscallOpenQueueAway
import Kernel.Proofs.NicAdminMacFillSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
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

omit [Kernel.Proofs.NetworkConfig] in
theorem OpenFill.clearTrackS (h : OpenFill m i x) (mt : Matches x y) (hi : i < 256) :
    Resolve.CopyTrackS w (Direct.Fill.cost 8296) y (OpenCleared m i) := by
  have call := h.actual mt
  have bounds := inodeAddr_bounds hi
  have save : ∀ j, j < 8 → ¬ StackCopy.PhysKeep (y.regs[4] - 8#64 + BitVec.ofNat 64 j) := by
    intro j hj
    rw [call.sp]
    change ¬ StackCopy.PhysKeep (0x123fe70 + BitVec.ofNat 64 j)
    have ea := addr_sum 0x123fe70 j (by simp only [BitVec.reduceToNat]; omega)
    simp only [BitVec.reduceToNat] at ea
    exact Resolve.physOff (by omega) (.inr (by omega))
  have dest : ∀ j, j < 8296 → ¬ StackCopy.PhysKeep (inodeAddr i + bump j) := by
    intro j hj
    have ea : (inodeAddr i + bump j).toNat = (inodeAddr i).toNat + j :=
      addr_sum _ j (by omega)
    exact Resolve.physOff (by omega) (.inl (by omega))
  refine (StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Fill.run_keepTameP
    (w := w) (C := True) (D := fun _ => False) (J := fun _ _ => False)
    call (by decide) (by decide) (fun _ => by omega) (fun _ => by omega) save dest).weaken ?_
  exact fun _ post => h.cleared mt hi post.1

theorem memsetPlanP {c : PlatformState} {u : View} (handler : KernelHandler w e sig)
    (rd : HighCert.Ready w e c) (ks : SlotModel.KernelState c) (hm : restricted w c.cpu.external)
    (h : OpenFill m i u) (mt : Matches u (view c)) (hi : i < 256) :
    ∃ cost, Resume.PlanCost e sig (OpenPhys w e sig b) cost k c (fun l d =>
      SegEnd w e sig b k c l d ∧ restricted w d.cpu.external ∧
        ∃ y, OpenCleared m i y ∧ Matches y (view d)) := by
  have clear := Resolve.copyFollowS (k := k) handler rd ks (.refl _) (.refl _) (h.clearTrackS mt hi)
  have copy := Paths.pathCopyS b rd.world hm clear
  exact ⟨_,resolveTypedP rd.world hm copy⟩

theorem verdictPlanP (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) {x : View} (mt : Matches x (view a)) (pc : x.pc = 0x203e30)
    (sp : x.regs[4] = 0x123fed0) (bp : x.regs[5] = 0x123ff10) (ram : x.ram = y.ram)
    (proc : x.regs[14] = y.regs[14]) (fd : x.regs[2] = y.regs[2])
    (err : x.regs[0] ≠ 0x4000000000000000)
    (grant : x.regs[6].setWidth 8 ≠ 0 → ∃ want : BitVec 32, want ≠ 0 ∧
      KernelObjects.Ramfs.PermOk (KernelObjects.Ramfs.inoMode y.ram i) (KernelObjects.Ramfs.inoUid y.ram i)
        (memLoad y.ram (Direct.ProcessRun.entryAddr p + 700) 32) want) :
    ∃ m, Resume.PlanCost e sig (OpenPhys w e sig b) m k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ u, (ExitE y u ∨ TailE p i y u) ∧ Matches u (view c)) := by
  refine relStepP (b := b) handler rd kc mt (verdictA (K := Widen ReleaseAll) pc) ?_
  rintro l c u seg ⟨up,tail,r13,keep,um⟩ rel
  refine ⟨0,.here ⟨seg,u,?_,rel⟩⟩
  have k4 := keep 4 (by decide) (by decide)
  rcases up with efe | e3c
  · exact .inl ⟨efe,k4.trans sp,by rw [keep 0 (by decide) (by decide)]; exact err,um.trans ram⟩
  · exact .inr ⟨e3c,k4.trans sp,(keep 5 (by decide) (by decide)).trans bp,
      (keep 14 (by decide) (by decide)).trans proc,(keep 2 (by decide) (by decide)).trans fd,
      r13,um.trans ram,grant (tail e3c)⟩

theorem permPlanP (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) {x : View} (mt : Matches x (view a)) (hi : i < 256)
    (pc : x.pc = 0x203e06) (cx : x.regs[1] = BitVec.ofNat 64 (8296*i))
    (procE : x.regs[14] = Direct.ProcessRun.entryAddr p)
    (small : x.regs[7].setWidth 32 &&& 7#32 = x.regs[7].setWidth 32)
    (nz : x.regs[7].setWidth 32 ≠ 0)
    (sp : x.regs[4] = 0x123fed0) (bp : x.regs[5] = 0x123ff10) (ram : x.ram = y.ram)
    (proc : x.regs[14] = y.regs[14]) (fd : x.regs[2] = y.regs[2]) :
    ∃ m, Resume.PlanCost e sig (OpenPhys w e sig b) m k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ u, (ExitE y u ∨ TailE p i y u) ∧ Matches u (view c)) := by
  refine relStepP (b := b) handler rd kc mt (permA (K := Widen ReleaseAll) hi pc cx procE small) ?_
  rintro l c u seg ⟨up,ax,keep,grant,um⟩ rel
  apply extendP seg
  refine verdictPlanP handler seg.ready seg.kernel rel up ((keep 4 (by decide) (by decide)).trans sp)
    ((keep 5 (by decide) (by decide)).trans bp) (um.trans ram)
    ((keep 14 (by decide) (by decide)).trans proc) ((keep 2 (by decide) (by decide)).trans fd)
    (by rw [ax]; decide) fun h6 => ⟨_,nz,?_⟩
  rw [← ram]
  exact grant h6

theorem fileModePlanP (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) {x : View} (mt : Matches x (view a)) (hi : i < 256)
    (pc : x.pc = 0x203de1) (cx : x.regs[1] = BitVec.ofNat 64 (8296*i))
    (procE : x.regs[14] = Direct.ProcessRun.entryAddr p)
    (sp : x.regs[4] = 0x123fed0) (bp : x.regs[5] = 0x123ff10) (ram : x.ram = y.ram)
    (proc : x.regs[14] = y.regs[14]) (fd : x.regs[2] = y.regs[2]) :
    ∃ m, Resume.PlanCost e sig (OpenPhys w e sig b) m k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ u, (ExitE y u ∨ TailE p i y u) ∧ Matches u (view c)) := by
  refine relStepP (b := b) handler rd kc mt (fileModeA (K := Widen ReleaseAll) pc) ?_
  rintro l c u seg ⟨up,keep,small,nz,um⟩ rel
  apply extendP seg
  exact permPlanP handler seg.ready seg.kernel rel hi up
    ((keep 1 (by decide) (by decide)).trans cx) ((keep 14 (by decide) (by decide)).trans procE)
    small nz ((keep 4 (by decide) (by decide)).trans sp) ((keep 5 (by decide) (by decide)).trans bp)
    (um.trans ram) ((keep 14 (by decide) (by decide)).trans proc)
    ((keep 2 (by decide) (by decide)).trans fd)

theorem dirPlanP (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) {x : View} (mt : Matches x (view a)) (hi : i < 256)
    (pc : x.pc = 0x203d25) (cx : x.regs[1] = BitVec.ofNat 64 (8296*i))
    (procE : x.regs[14] = Direct.ProcessRun.entryAddr p)
    (sp : x.regs[4] = 0x123fed0) (bp : x.regs[5] = 0x123ff10) (ram : x.ram = y.ram)
    (proc : x.regs[14] = y.regs[14]) (fd : x.regs[2] = y.regs[2]) :
    ∃ m, Resume.PlanCost e sig (OpenPhys w e sig b) m k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ u, (ExitE y u ∨ TailE p i y u) ∧ Matches u (view c)) := by
  refine relStepP (b := b) handler rd kc mt (dirTruncA (K := Widen ReleaseAll) pc) ?_
  rintro l c u seg ⟨up,ax,r6,keep,um⟩ rel
  apply extendP seg
  have k4 := (keep 4 (by decide) (by decide)).trans sp
  have k5 := (keep 5 (by decide) (by decide)).trans bp
  have k14 := (keep 14 (by decide) (by decide)).trans proc
  have k2 := (keep 2 (by decide) (by decide)).trans fd
  have k1 := (keep 1 (by decide) (by decide)).trans cx
  have kE := (keep 14 (by decide) (by decide)).trans procE
  rcases up with e30 | d3a
  · exact verdictPlanP handler seg.ready seg.kernel rel e30 k4 k5 (um.trans ram) k14 k2
      (by rw [ax]; decide) fun h6 => absurd (by rw [r6]; rfl) h6
  refine relStepP (b := b) handler seg.ready seg.kernel rel (dirModeA (K := Widen ReleaseAll) d3a) ?_
  rintro l' c' v seg' ⟨vp,r7,keep',vm⟩ rel'
  apply extendP seg'
  rcases vp with e06 | d48
  · exact permPlanP handler seg'.ready seg'.kernel rel' hi e06
      ((keep' 1 (by decide) (by decide)).trans k1) ((keep' 14 (by decide) (by decide)).trans kE)
      (by rw [r7]; decide) (by rw [r7]; decide)
      ((keep' 4 (by decide) (by decide)).trans k4) ((keep' 5 (by decide) (by decide)).trans k5)
      (vm.trans (um.trans ram)) ((keep' 14 (by decide) (by decide)).trans k14)
      ((keep' 2 (by decide) (by decide)).trans k2)
  refine relStepP (b := b) handler seg'.ready seg'.kernel rel'
    (dirJumpA (K := Widen ReleaseAll) d48) ?_
  rintro l'' c'' t seg'' ⟨tp,tr,tm⟩ rel''
  apply extendP seg''
  refine verdictPlanP handler seg''.ready seg''.kernel rel'' tp
    (by rw [tr,keep' 4 (by decide) (by decide)]; exact k4)
    (by rw [tr,keep' 5 (by decide) (by decide)]; exact k5) (tm.trans (vm.trans (um.trans ram)))
    (by rw [tr,keep' 14 (by decide) (by decide)]; exact k14)
    (by rw [tr,keep' 2 (by decide) (by decide)]; exact k2)
    (by rw [tr,keep' 0 (by decide) (by decide),ax]; decide) fun h6 => absurd ?_ h6
  rw [tr,keep' 6 (by decide) (by decide),r6]
  rfl

theorem kindPlanP (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) {x : View} (mt : Matches x (view a)) (hi : i < 256)
    (pc : x.pc = 0x203d08) (cx : x.regs[1] = (BitVec.ofNat 32 i).setWidth 64)
    (procE : x.regs[14] = Direct.ProcessRun.entryAddr p)
    (sp : x.regs[4] = 0x123fed0) (bp : x.regs[5] = 0x123ff10) (ram : x.ram = y.ram)
    (proc : x.regs[14] = y.regs[14]) (fd : x.regs[2] = y.regs[2]) :
    ∃ m, Resume.PlanCost e sig (OpenPhys w e sig b) m k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ u, (ExitE y u ∨ TailE p i y u) ∧ Matches u (view c)) := by
  refine relStepP (b := b) handler rd kc mt (existsKindA (K := Widen ReleaseAll) hi pc cx) ?_
  rintro l c u seg ⟨up,r1,keep,um⟩ rel
  apply extendP seg
  have k4 := (keep 4 (by decide) (by decide)).trans sp
  have k5 := (keep 5 (by decide) (by decide)).trans bp
  have k14 := (keep 14 (by decide) (by decide)).trans proc
  have k2 := (keep 2 (by decide) (by decide)).trans fd
  have kE := (keep 14 (by decide) (by decide)).trans procE
  rcases up with de1 | d25
  · exact fileModePlanP handler seg.ready seg.kernel rel hi de1 r1 kE k4 k5 (um.trans ram) k14 k2
  · exact dirPlanP handler seg.ready seg.kernel rel hi d25 r1 kE k4 k5 (um.trans ram) k14 k2

theorem existsPlanP (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (mt : Matches y (view a)) (hi : i < 256)
    (pc : y.pc = 0x203cf3) (cx : y.regs[1] = (BitVec.ofNat 32 i).setWidth 64)
    (procE : y.regs[14] = Direct.ProcessRun.entryAddr p)
    (sp : y.regs[4] = 0x123fed0) (bp : y.regs[5] = 0x123ff10) :
    ∃ m, Resume.PlanCost e sig (OpenPhys w e sig b) m k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ u, (ExitE y u ∨ TailE p i y u) ∧ Matches u (view c)) := by
  refine relStepP (b := b) handler rd kc mt (existsExclA (K := Widen ReleaseAll) pc) ?_
  rintro l c u seg ⟨up,ax,keep,um⟩ rel
  have k4 := (keep 4 (by decide) (by decide)).trans sp
  rcases up with efe | d08
  · exact ⟨0,.here ⟨seg,u,.inl ⟨efe,k4,by rw [ax]; decide,um⟩,rel⟩⟩
  apply extendP seg
  exact kindPlanP handler seg.ready seg.kernel rel hi d08 ((keep 1 (by decide) (by decide)).trans cx)
    ((keep 14 (by decide) (by decide)).trans procE) k4 ((keep 5 (by decide) (by decide)).trans bp)
    um (keep 14 (by decide) (by decide)) (keep 2 (by decide) (by decide))

theorem scanPlanP (handler : KernelHandler w e sig) :
    ∀ fuel j (a : PlatformState) (k : Nat) (x : View), j + fuel = 256 → 1 ≤ j → j < 256 →
      SlotModel.Ready w e a → SlotModel.KernelState a → restricted w a.cpu.external →
      Matches x (view a) → InodeScan m j x → x.pc = 0x203ba0 →
      ∃ cost, Resume.PlanCost e sig (OpenPhys w e sig b) cost k a (fun l c =>
        SegEnd w e sig b k a l c ∧ restricted w c.cpu.external ∧
          ∃ u, ScanOut m u ∧ Matches u (view c))
  | 0, j, _, _, _, stop, _, hj, _, _, _, _, _, _ => absurd stop (by omega)
  | fuel+1, j, a, k, x, stop, pos, hj, rd, kc, hm, mt, h, pc => by
    refine relStepRP (b := b) handler rd kc hm mt (scanProbeA (K := Widen ReleaseAll) h pc hj) ?_
    rintro l c u seg hc ⟨up,hu,bx,id⟩ rel
    by_cases vac : inoId m j = 0
    · rw [ite_eq_left vac] at up
      exact ⟨0,.here ⟨seg,hc,u,.inl ⟨up,j,pos,hj,hu,bx,by rw [id,vac],vac⟩,rel⟩⟩
    rw [ite_eq_right vac] at up
    apply extendP seg
    refine relStepRP (b := b) handler seg.ready seg.kernel hc rel
      (scanNextA (K := Widen ReleaseAll) hu up hj id vac) ?_
    rintro l' c' v seg' hc' ⟨vp,hv⟩ rel'
    by_cases last : j+1 = 256
    · rw [ite_eq_left last] at vp
      rw [last] at hv
      exact ⟨0,.here ⟨seg',hc',v,.inr ⟨vp,hv⟩,rel'⟩⟩
    rw [ite_eq_right last] at vp
    apply extendP seg'
    exact scanPlanP handler fuel (j+1) c' l' v (by omega) (by omega) (by omega) seg'.ready
      seg'.kernel hc' rel' hv vp

theorem afterAllocPlanP (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches v (view a))
    (pc : v.pc = 0x203dca) (sp : v.regs[4] = 0x123fed0) (bp : v.regs[5] = 0x123ff10) :
    ∃ m, Resume.PlanCost e sig (OpenPhys w e sig b) m k a (fun l c =>
      SegEnd w e sig b k a l c ∧ restricted w c.cpu.external ∧
        ∃ u, ((ExitE v u ∧ v.regs[0].msb = true) ∨ TailC v u) ∧ Matches u (view c)) := by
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
      intro eq
      rw [eq] at neg
      exact absurd neg (by decide)
  · rw [ite_eq_right neg] at up
    refine relStepRP (b := b) handler seg.ready seg.kernel hc rel
      (createdA (K := Widen ReleaseAll) release_area up (by rw [ur]; exact bp)) ?_
    rintro l' c' t seg' hc' ⟨tp,t2,t13,keep,tm⟩ rel'
    rw [ur,ite_eq_right neg] at tp
    refine ⟨0,.here ⟨seg',hc',t,.inr ⟨tp,?_,?_,?_,by rw [t2,ur],t13,by rw [tm,um,ur],
      by simpa using neg⟩,rel'⟩⟩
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
        v.regs[12] = b12 ∧ v.regs[14] = b14 ∧ v.regs[0] = bump i ∧
        Frame (Paths.nameOutside i) (openHeadRam y.ram i) v.ram ∧
        ((ExitE v u ∧ v.regs[0].msb = true) ∨ TailC v u) ∧ Matches u (view c)) := by
  obtain ⟨cost,n,fr,cert⟩ := h.named hi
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
  exact ⟨m',pl.weaken fun ⟨s,r,t,out,tm⟩ => ⟨s,r,v,t,v12,v14,v0,by rw [vm]; exact fr,out,tm⟩⟩

theorem enospcPlanP {x : View} {b3 b12 b13 b14 b15 : Addr}
    (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches x (view a))
    (pc : x.pc = 0x203c5b) (sp : x.regs[4] = 0x123fe80)
    (saved : OpenSaved x.ram b3 b12 b13 b14 b15 0x123ff10) :
    ∃ cost, Resume.PlanCost e sig (OpenPhys w e sig b) cost k a (fun l c =>
      SegEnd w e sig b k a l c ∧ restricted w c.cpu.external ∧ ∃ v u,
        v.regs[12] = b12 ∧ v.regs[14] = b14 ∧ v.regs[0] = x.regs[0] ∧ v.ram = x.ram ∧
        ((ExitE v u ∧ v.regs[0].msb = true) ∨ TailC v u) ∧ Matches u (view c)) := by
  refine relStepRP (b := b) handler rd kc hm mt ((inodeReturnA pc sp saved).mono widen_kept) ?_
  rintro l c v seg hc ⟨vp,v4,v3,v12,v13,v14,v15,v5,vk,vm⟩ rel
  apply extendP seg
  obtain ⟨m',pl⟩ := afterAllocPlanP (b := b) (k := l) handler seg.ready seg.kernel hc rel vp v4 v5
  exact ⟨m',pl.weaken fun ⟨s,r,t,out,tm⟩ =>
    ⟨s,r,v,t,v12,v14,vk 0 (by decide) (by decide),vm,out,tm⟩⟩

theorem absentPlanP (handler : KernelHandler w e sig) (hrd : HighCert.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches y0 (view a))
    (pc : y0.pc = 0x203d55) (hd : d < 256) (sp : y0.regs[4] = 0x123fed0)
    (bp : y0.regs[5] = 0x123ff10) (dir : memLoad y0.ram 0x123fee0 32 = BitVec.ofNat 32 d)
    (procE : y0.regs[14] = Direct.ProcessRun.entryAddr p) :
    ∃ cost, Resume.PlanCost e sig (OpenPhys w e sig b) cost k a (fun l c =>
      SegEnd w e sig b k a l c ∧ restricted w c.cpu.external ∧
        ∃ u, (LowExit y0 u ∨ MadeTail y0 u) ∧ Matches u (view c)) := by
  refine relStepRP (b := b) handler hrd.toReady kc hm mt (absentCreatA (K := Widen ReleaseAll) pc) ?_
  rintro l1 c1 u1 s1 h1 ⟨p1,a1,k1,m1⟩ r1
  have sp1 : u1.regs[4] = 0x123fed0 := (k1 4 (by decide) (by decide)).trans sp
  rcases p1 with e1 | d65
  · exact ⟨0,.here ⟨s1,h1,u1,.inl ⟨e1,sp1,by rw [a1]; decide,by rw [m1]; exact Frame.refl _⟩,r1⟩⟩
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
    (absentPermA (K := Widen ReleaseAll) hd d7c si2
      ((k2 14 (by decide) (by decide)).trans ((k1 14 (by decide) (by decide)).trans procE))) ?_
  rintro l3 c3 u3 s3 h3 ⟨p3,a3,k3,m3⟩ r3
  have sp3 : u3.regs[4] = 0x123fed0 := (k3 4 (by decide) (by decide)).trans sp2
  have ram3 : u3.ram = y0.ram := m3.trans (m2.trans m1)
  rcases p3 with e3 | dae
  · exact ⟨0,.here ⟨s3,h3,u3,.inl ⟨e3,sp3,by rw [a3]; decide,by rw [ram3]; exact Frame.refl _⟩,r3⟩⟩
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
    (inodeEnterA (K := Widen ReleaseAll) release_area dae sp3) ?_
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
  rcases ent.pc with c5b | b8f
  · apply extendP s4
    obtain ⟨m',pl⟩ := enospcPlanP (b := b) (k := l4) handler s4.ready s4.kernel h4 r4 c5b ent.sp savedE
    refine ⟨m',pl.weaken fun ⟨s,r,v,t,_,_,v0,vm,out,tm⟩ => ⟨s,r,t,?_,tm⟩⟩
    rcases out with ⟨ex,_⟩ | tc
    · exact .inl ⟨ex.pc,ex.sp,ex.value,by rw [ex.ram,vm]; exact lowE⟩
    · exact absurd tc.ok (by rw [v0,ent.ax]; decide)
  apply extendP s4
  refine relStepRP (b := b) handler s4.ready s4.kernel h4 r4
    (scanStartA (K := Widen ReleaseAll) b8f ent.sp ent.bp ent.name) ?_
  rintro l5 c5 u5 s5 h5 ⟨p5,hs5⟩ r5
  apply extendP s5
  obtain ⟨m6,scan⟩ := scanPlanP (m := u4.ram) (b := b) handler 255 1 c5 l5 u5 rfl (Nat.le_refl _)
    (by decide) s5.ready s5.kernel h5 r5 hs5 p5
  obtain ⟨m7,total⟩ := RunGuardCold.Cost.bindVariable scan
    (S := fun l c => SegEnd w e sig b l5 c5 l c ∧ restricted w c.cpu.external ∧
      ∃ u, (LowExit y0 u ∨ MadeTail y0 u) ∧ Matches u (view c)) (by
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
          ∃ u, (LowExit y0 u ∨ MadeTail y0 u) ∧ Matches u (view c)) (by
        rintro l8 c8 ⟨s8,h8,yc,cl,r8⟩
        apply extendP s8
        obtain ⟨m10,post⟩ := postMemsetPlanP (b := b) (k := l8) handler s8.ready s8.kernel h8 r8
          cl hi savedE
        refine ⟨m10,post.weaken fun ⟨s,r,v,t,v12,v14,v0,vfr,out,tm⟩ => ⟨s,r,t,?_,tm⟩⟩
        rcases out with ⟨_,neg⟩ | tc
        · exact absurd neg (by rw [v0,smallBump hi]; decide)
        · refine .inr ⟨tc.pc,tc.sp,tc.bp,by rw [tc.proc,v14,p14],by rw [tc.fd,v12,p2'],
            tc.created,i,u4.ram,yc,v.ram,pos,hi,free,lowE,parE,cl,vfr,?_⟩
          rw [tc.ram,v0])
      exact ⟨m8+m9,tot⟩
    · refine relStepRP (b := b) handler s6.ready s6.kernel h6 r6
        (enospcA (K := Widen ReleaseAll) c54) ?_
      rintro l7 c7 u7 s7 h7 ⟨p7,a7,k7,m7'⟩ r7'
      apply extendP s7
      have savedS : OpenSaved u7.ram u3.regs[3] u3.regs[2] u3.regs[13] u3.regs[14] u3.regs[15]
          0x123ff10 := by rw [m7',hsc.ram]; exact savedE
      obtain ⟨m',pl⟩ := enospcPlanP (b := b) (k := l7) handler s7.ready s7.kernel h7 r7' p7
        ((k7 4 (by decide) (by decide)).trans hsc.sp) savedS
      refine ⟨m',pl.weaken fun ⟨s,r,v,t,_,_,v0,vm,out,tm⟩ => ⟨s,r,t,?_,tm⟩⟩
      rcases out with ⟨ex,_⟩ | tc
      · exact .inl ⟨ex.pc,ex.sp,ex.value,by rw [ex.ram,vm,m7',hsc.ram]; exact lowE⟩
      · exact absurd tc.ok (by rw [v0,a7]; decide))
  exact ⟨m6+m7,total⟩

theorem splitPlanP (handler : KernelHandler w e sig) (hrd : HighCert.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches y (view a))
    (res : OpenResolved rs m z) (h : AtSplit rs p z y)
    (proc : rs[7] = Direct.ProcessRun.entryAddr p) :
    ∃ cost, Resume.PlanCost e sig (OpenPhys w e sig b) cost k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ u, (HeadExit rs z u ∨ (∃ i, i < 256 ∧ memLoad y.ram 0x123fee4 32 = BitVec.ofNat 32 i ∧ TailE p i y u) ∨
        MadeTail y u) ∧ Matches u (view c)) := by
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
    obtain ⟨cost,pl⟩ := absentPlanP (b := b) (k := k) handler hrd kc hm mt pc
      (d := (memLoad y.ram 0x123fee0 32).toNat) (by rw [dirW]; exact ok.1) h.sp h.bp
      (word_ofNat _) procE
    obtain ⟨m',total⟩ := RunGuardCold.Cost.bindVariable pl
      (S := fun l c => SegEnd w e sig b k a l c ∧ ∃ u, (HeadExit rs z u ∨
        (∃ i, i < 256 ∧ memLoad y.ram 0x123fee4 32 = BitVec.ofNat 32 i ∧ TailE p i y u) ∨ MadeTail y u) ∧ Matches u (view c)) (by
      rintro l c ⟨s,_,u,out,um⟩
      rcases out with lx | made
      · apply extendP s
        refine relStepP (b := b) handler s.ready s.kernel um
          (splitExit res h lx.pc lx.sp lx.value lx.ram) ?_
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
    obtain ⟨cost,pl⟩ := existsPlanP (b := b) (k := k) handler hrd.toReady kc mt hi pc cx procE
      h.sp h.bp
    obtain ⟨m',total⟩ := RunGuardCold.Cost.bindVariable pl
      (S := fun l c => SegEnd w e sig b k a l c ∧ ∃ u, (HeadExit rs z u ∨
        (∃ i, i < 256 ∧ memLoad y.ram 0x123fee4 32 = BitVec.ofNat 32 i ∧ TailE p i y u) ∨ MadeTail y u) ∧ Matches u (view c)) (by
      rintro l c ⟨s,u,out,um⟩
      rcases out with ex | tail
      · apply extendP s
        refine relStepP (b := b) handler s.ready s.kernel um
          (splitExit res h ex.pc ex.sp ex.value (by rw [ex.ram]; exact Frame.refl _)) ?_
        rintro l' c' t s' hx tm
        exact ⟨0,.here ⟨s',t,.inl hx,tm⟩⟩
      · exact ⟨0,.here ⟨s,u,.inr (.inl ⟨_,hi,word_ofNat _,tail⟩),um⟩⟩)
    exact ⟨cost+m',total⟩

theorem bodyPlanP (handler : KernelHandler w e sig) (hrd : HighCert.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches z (view a))
    (res : OpenResolved rs m z) (proc : rs[7] = Direct.ProcessRun.entryAddr p)
    (rt : RuntimeTables w z.ram)
    (uid : memLoad z.ram (Direct.ProcessRun.entryAddr p + 700) 32 ≠ 0) :
    ∃ cost, Resume.PlanCost e sig (OpenPhys w e sig b) cost k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ v, (OpenDone w rs p z v ∧ Frame (AwayKeep p) z.ram v.ram) ∧
        Matches v (view c)) := by
  obtain ⟨n0,cert⟩ := headA res proc
  refine relStepRP (b := b) handler hrd.toReady kc hm mt cert ?_
  rintro l c y seg hc out rel
  rcases out with hx | hs
  · exact ⟨0,.here ⟨seg,y,⟨doneHead hx rt,hx.ram.mono fun _ hq => (awayScratch hq).2⟩,rel⟩⟩
  apply extendP seg
  obtain ⟨c1,pl⟩ := splitPlanP (b := b) (k := l) handler (Paths.pathHighReady hrd seg) seg.kernel hc
    rel res hs proc
  obtain ⟨c2,total⟩ := RunGuardCold.Cost.bindVariable pl
    (S := fun l' c' => SegEnd w e sig b l c l' c' ∧ ∃ v, (OpenDone w rs p z v ∧
      Frame (AwayKeep p) z.ram v.ram) ∧ Matches v (view c'))
    (by
    rintro l2 c2 ⟨s2,u,out,um⟩
    rcases out with hx | ⟨i,hi,ino,tl⟩ | made
    · exact ⟨0,.here ⟨s2,u,⟨doneHead hx rt,hx.ram.mono fun _ hq => (awayScratch hq).2⟩,um⟩⟩
    · apply extendP s2
      obtain ⟨d,cert⟩ := existingTail rt res hs proc tl hi ino uid
      have fk : Frame (OpenKeep p) z.ram u.ram := by rw [tl.ram]; exact splitKeep hs
      have fa : Frame (AwayKeep p) z.ram u.ram := by rw [tl.ram]; exact splitAway hs
      have fc : Frame ChanKeep z.ram u.ram := by rw [tl.ram]; exact (splitFrame hs).mono chanTail
      refine relStepP (b := b) handler s2.ready s2.kernel um cert ?_
      rintro l3 c3 v s3 ⟨out,rtv,fresh⟩ vm
      exact ⟨0,.here ⟨s3,v,⟨doneOutcome hi fk fc out rtv fresh,fa.trans (outcomeAway hi out)⟩,vm⟩⟩
    · apply extendP s2
      obtain ⟨i,d,hi,cert⟩ := createdTail rt res hs proc made
      obtain ⟨_,_,_,_,_,hi',_,low,_,cl,names,ram⟩ := made.made
      have fk : Frame (OpenKeep p) z.ram u.ram := by rw [ram]; exact madeKeep hs hi' low cl names _
      have fa : Frame (AwayKeep p) z.ram u.ram := by rw [ram]; exact madeAway hs hi' low cl names _
      have fc : Frame ChanKeep z.ram u.ram := by
        rw [ram]; exact (madeFrame hs hi' low cl names _).mono chanTail
      refine relStepP (b := b) handler s2.ready s2.kernel um cert ?_
      rintro l3 c3 v s3 ⟨out,rtv,fresh⟩ vm
      exact ⟨0,.here ⟨s3,v,⟨doneOutcome hi fk fc out rtv fresh,fa.trans (outcomeAway hi out)⟩,vm⟩⟩)
  exact ⟨c1+c2,total⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
