import Kernel.Proofs.ProcessFilesOpenEffectTests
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

structure Authorized (p : Fin 16) (i : Nat) (y : View) : Prop where
  allowed : KernelObjects.Ramfs.PermOk (KernelObjects.Ramfs.inoMode y.ram i)
    (KernelObjects.Ramfs.inoUid y.ram i) (Paths.callerUid p y.ram) (request y.regs[3] y.regs[12])
  nonzero : request y.regs[3] y.regs[12] ≠ 0
  trunc : y.regs[3].setWidth 32 &&& 0x200 ≠ 0 → Open.Mode.bits y.ram i ≠ 0x4000

structure Existing (p : Fin 16) (i : Nat) (y u : View) : Prop where
  tail : TailE p i y u
  flags : u.regs[3] = y.regs[3]
  auth : Authorized p i y

theorem verdictPlanP (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) {x : View} (mt : Matches x (view a)) (pc : x.pc = 0x203e30)
    (sp : x.regs[4] = 0x123fed0) (bp : x.regs[5] = 0x123ff10) (ram : x.ram = y.ram)
    (proc : x.regs[14] = y.regs[14]) (fd : x.regs[2] = y.regs[2])
    (flags : x.regs[3] = y.regs[3]) (err : x.regs[0].msb = true)
    (grant : x.regs[6].setWidth 8 ≠ 0 → Authorized p i y) :
    ∃ m, Resume.PlanCost e sig (OpenPhys w e sig b) m k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ u, (Signed.ExitE y u ∨ Existing p i y u) ∧ Matches u (view c)) := by
  refine relStepP (b := b) handler rd kc mt (verdictA (K := Widen ReleaseAll) pc) ?_
  rintro l c u seg ⟨up,tail,r13,keep,um⟩ rel
  refine ⟨0,.here ⟨seg,u,?_,rel⟩⟩
  have k4 := keep 4 (by decide) (by decide)
  rcases up with efe | e3c
  · exact .inl ⟨efe,k4.trans sp,by rw [keep 0 (by decide) (by decide)]; exact err,um.trans ram⟩
  · have g := grant (tail e3c)
    exact .inr ⟨⟨e3c,k4.trans sp,(keep 5 (by decide) (by decide)).trans bp,
      (keep 14 (by decide) (by decide)).trans proc,(keep 2 (by decide) (by decide)).trans fd,
      r13,um.trans ram,_,g.nonzero,g.allowed⟩,(keep 3 (by decide) (by decide)).trans flags,g⟩

theorem permPlanP (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) {x : View} (mt : Matches x (view a)) (hi : i < 256)
    (pc : x.pc = 0x203e06) (cx : x.regs[1] = BitVec.ofNat 64 (8296*i))
    (procE : x.regs[14] = Direct.ProcessRun.entryAddr p)
    (small : x.regs[7].setWidth 32 &&& 7#32 = x.regs[7].setWidth 32)
    (nz : x.regs[7].setWidth 32 ≠ 0)
    (flags : x.regs[3] = y.regs[3])
    (req : x.regs[7].setWidth 32 = request y.regs[3] y.regs[12])
    (trunc : y.regs[3].setWidth 32 &&& 0x200 ≠ 0 → Open.Mode.bits y.ram i ≠ 0x4000)
    (sp : x.regs[4] = 0x123fed0) (bp : x.regs[5] = 0x123ff10) (ram : x.ram = y.ram)
    (proc : x.regs[14] = y.regs[14]) (fd : x.regs[2] = y.regs[2]) :
    ∃ m, Resume.PlanCost e sig (OpenPhys w e sig b) m k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ u, (Signed.ExitE y u ∨ Existing p i y u) ∧ Matches u (view c)) := by
  refine relStepP (b := b) handler rd kc mt (permA (K := Widen ReleaseAll) hi pc cx procE small) ?_
  rintro l c u seg ⟨up,ax,keep,grant,um⟩ rel
  apply extendP seg
  refine verdictPlanP handler seg.ready seg.kernel rel up ((keep 4 (by decide) (by decide)).trans sp)
    ((keep 5 (by decide) (by decide)).trans bp) (um.trans ram)
    ((keep 14 (by decide) (by decide)).trans proc) ((keep 2 (by decide) (by decide)).trans fd)
    ((keep 3 (by decide) (by decide)).trans flags)
    (by rw [ax]; decide) fun h6 => ⟨?_,by rw [← req]; exact nz,trunc⟩
  rw [← ram,← req]
  exact grant h6

theorem fileModePlanP (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) {x : View} (mt : Matches x (view a)) (hi : i < 256)
    (pc : x.pc = 0x203de1) (cx : x.regs[1] = BitVec.ofNat 64 (8296*i))
    (procE : x.regs[14] = Direct.ProcessRun.entryAddr p)
    (flags : x.regs[3] = y.regs[3]) (acc : x.regs[12] = y.regs[12])
    (regular : Open.Mode.bits y.ram i ≠ 0x4000)
    (sp : x.regs[4] = 0x123fed0) (bp : x.regs[5] = 0x123ff10) (ram : x.ram = y.ram)
    (proc : x.regs[14] = y.regs[14]) (fd : x.regs[2] = y.regs[2]) :
    ∃ m, Resume.PlanCost e sig (OpenPhys w e sig b) m k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ u, (Signed.ExitE y u ∨ Existing p i y u) ∧ Matches u (view c)) := by
  refine relStepP (b := b) handler rd kc mt (fileAccess (K := Widen ReleaseAll) pc) ?_
  rintro l c u seg ⟨up,keep,small,nz,want,um⟩ rel
  apply extendP seg
  exact permPlanP handler seg.ready seg.kernel rel hi up
    ((keep 1 (by decide) (by decide)).trans cx) ((keep 14 (by decide) (by decide)).trans procE)
    small nz ((keep 3 (by decide) (by decide)).trans flags)
    (by rw [want,flags,acc]) (fun _ => regular)
    ((keep 4 (by decide) (by decide)).trans sp) ((keep 5 (by decide) (by decide)).trans bp)
    (um.trans ram) ((keep 14 (by decide) (by decide)).trans proc)
    ((keep 2 (by decide) (by decide)).trans fd)

theorem dirPlanP (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) {x : View} (mt : Matches x (view a)) (hi : i < 256)
    (pc : x.pc = 0x203d25) (cx : x.regs[1] = BitVec.ofNat 64 (8296*i))
    (procE : x.regs[14] = Direct.ProcessRun.entryAddr p)
    (flags : x.regs[3] = y.regs[3]) (acc : x.regs[12] = y.regs[12])
    (sp : x.regs[4] = 0x123fed0) (bp : x.regs[5] = 0x123ff10) (ram : x.ram = y.ram)
    (proc : x.regs[14] = y.regs[14]) (fd : x.regs[2] = y.regs[2]) :
    ∃ m, Resume.PlanCost e sig (OpenPhys w e sig b) m k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ u, (Signed.ExitE y u ∨ Existing p i y u) ∧ Matches u (view c)) := by
  refine relStepP (b := b) handler rd kc mt (truncTest (K := Widen ReleaseAll) pc) ?_
  rintro l c u seg ⟨up,ax,r6,keep,um⟩ rel
  apply extendP seg
  have k4 := (keep 4 (by decide) (by decide)).trans sp
  have k5 := (keep 5 (by decide) (by decide)).trans bp
  have k14 := (keep 14 (by decide) (by decide)).trans proc
  have k2 := (keep 2 (by decide) (by decide)).trans fd
  have k1 := (keep 1 (by decide) (by decide)).trans cx
  have kE := (keep 14 (by decide) (by decide)).trans procE
  have k3 := (keep 3 (by decide) (by decide)).trans flags
  rw [flags] at up
  by_cases no : y.regs[3].setWidth 32 &&& 0x200 = 0
  rotate_left
  · rw [ite_eq_right no] at up
    exact verdictPlanP handler seg.ready seg.kernel rel up k4 k5 (um.trans ram) k14 k2 k3
      (by rw [ax]; decide) fun h6 => absurd (by rw [r6]; rfl) h6
  rw [ite_eq_left no] at up
  refine relStepP (b := b) handler seg.ready seg.kernel rel (accessTest (K := Widen ReleaseAll) up) ?_
  rintro l' c' v seg' ⟨vp,r7,keep',vm⟩ rel'
  apply extendP seg'
  rw [keep 12 (by decide) (by decide),acc] at vp
  by_cases read : y.regs[12].setWidth 32 = 0
  · rw [ite_eq_left read] at vp
    exact permPlanP handler seg'.ready seg'.kernel rel' hi vp
      ((keep' 1 (by decide) (by decide)).trans k1) ((keep' 14 (by decide) (by decide)).trans kE)
      (by rw [r7]; decide) (by rw [r7]; decide)
      ((keep' 3 (by decide) (by decide)).trans k3) (by rw [r7,request,read,no]; decide)
      (fun hn => (hn no).elim)
      ((keep' 4 (by decide) (by decide)).trans k4) ((keep' 5 (by decide) (by decide)).trans k5)
      (vm.trans (um.trans ram)) ((keep' 14 (by decide) (by decide)).trans k14)
      ((keep' 2 (by decide) (by decide)).trans k2)
  rw [ite_eq_right read] at vp
  refine relStepP (b := b) handler seg'.ready seg'.kernel rel'
    (dirJumpA (K := Widen ReleaseAll) vp) ?_
  rintro l'' c'' t seg'' ⟨tp,tr,tm⟩ rel''
  apply extendP seg''
  refine verdictPlanP handler seg''.ready seg''.kernel rel'' tp
    (by rw [tr,keep' 4 (by decide) (by decide)]; exact k4)
    (by rw [tr,keep' 5 (by decide) (by decide)]; exact k5) (tm.trans (vm.trans (um.trans ram)))
    (by rw [tr,keep' 14 (by decide) (by decide)]; exact k14)
    (by rw [tr,keep' 2 (by decide) (by decide)]; exact k2)
    (by rw [tr,keep' 3 (by decide) (by decide)]; exact k3)
    (by rw [tr,keep' 0 (by decide) (by decide),ax]; decide) fun h6 => absurd ?_ h6
  rw [tr,keep' 6 (by decide) (by decide),r6]
  rfl

theorem kindPlanP (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) {x : View} (mt : Matches x (view a)) (hi : i < 256)
    (pc : x.pc = 0x203d08) (cx : x.regs[1] = (BitVec.ofNat 32 i).setWidth 64)
    (procE : x.regs[14] = Direct.ProcessRun.entryAddr p)
    (flags : x.regs[3] = y.regs[3]) (acc : x.regs[12] = y.regs[12])
    (sp : x.regs[4] = 0x123fed0) (bp : x.regs[5] = 0x123ff10) (ram : x.ram = y.ram)
    (proc : x.regs[14] = y.regs[14]) (fd : x.regs[2] = y.regs[2]) :
    ∃ m, Resume.PlanCost e sig (OpenPhys w e sig b) m k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ u, (Signed.ExitE y u ∨ Existing p i y u) ∧ Matches u (view c)) := by
  refine relStepP (b := b) handler rd kc mt (kindTest (K := Widen ReleaseAll) hi pc cx) ?_
  rintro l c u seg ⟨up,r1,keep,um⟩ rel
  apply extendP seg
  have k4 := (keep 4 (by decide) (by decide)).trans sp
  have k5 := (keep 5 (by decide) (by decide)).trans bp
  have k14 := (keep 14 (by decide) (by decide)).trans proc
  have k2 := (keep 2 (by decide) (by decide)).trans fd
  have kE := (keep 14 (by decide) (by decide)).trans procE
  have k3 := (keep 3 (by decide) (by decide)).trans flags
  have k12 := (keep 12 (by decide) (by decide)).trans acc
  rw [ram] at up
  by_cases dir : Open.Mode.bits y.ram i = 0x4000
  · rw [ite_eq_left dir] at up
    exact dirPlanP handler seg.ready seg.kernel rel hi up r1 kE k3 k12 k4 k5 (um.trans ram) k14 k2
  rw [ite_eq_right dir] at up
  exact fileModePlanP handler seg.ready seg.kernel rel hi up r1 kE k3 k12 dir k4 k5 (um.trans ram) k14 k2

theorem existsPlanP (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (mt : Matches y (view a)) (hi : i < 256)
    (pc : y.pc = 0x203cf3) (cx : y.regs[1] = (BitVec.ofNat 32 i).setWidth 64)
    (procE : y.regs[14] = Direct.ProcessRun.entryAddr p)
    (sp : y.regs[4] = 0x123fed0) (bp : y.regs[5] = 0x123ff10) :
    ∃ m, Resume.PlanCost e sig (OpenPhys w e sig b) m k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ u, (Signed.ExitE y u ∨ Existing p i y u) ∧ Matches u (view c)) := by
  refine relStepP (b := b) handler rd kc mt (existsExclA (K := Widen ReleaseAll) pc) ?_
  rintro l c u seg ⟨up,ax,keep,um⟩ rel
  have k4 := (keep 4 (by decide) (by decide)).trans sp
  rcases up with efe | d08
  · exact ⟨0,.here ⟨seg,u,.inl ⟨efe,k4,by rw [ax]; decide,um⟩,rel⟩⟩
  apply extendP seg
  exact kindPlanP handler seg.ready seg.kernel rel hi d08 ((keep 1 (by decide) (by decide)).trans cx)
    ((keep 14 (by decide) (by decide)).trans procE)
    (keep 3 (by decide) (by decide)) (keep 12 (by decide) (by decide)) k4 ((keep 5 (by decide) (by decide)).trans bp)
    um (keep 14 (by decide) (by decide)) (keep 2 (by decide) (by decide))

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
