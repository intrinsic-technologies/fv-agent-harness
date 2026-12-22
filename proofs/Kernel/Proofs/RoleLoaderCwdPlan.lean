import Kernel.Proofs.RoleLoaderCwdRole
import Kernel.Proofs.BootContinuationReportPlan
import Kernel.Proofs.LoaderBoundaryColdHandoff

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader.Cwd
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Registry
open LoaderBoundary (RoleValidation Linked RoleWrites ColdEvidence Arrival MappedImage ServiceImage)
open EntryRestore.Handoff (StringReady)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

def Values (m : Ram) : Prop := word m 0 = 0 ∧ word m 1 = 3 ∧ word m 2 = 0

def Small (m : Ram) : Prop := ∀ i : Fin 16, i.val < 3 → (word m i).toNat < 256

omit [Kernel.Proofs.NetworkConfig] in
theorem Values.small {m : Ram} (h : Values m) : Small m := by
  intro i lt
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases cases with v | v | v
  · obtain rfl : i = 0 := Fin.ext v
    rw [h.1]; decide
  · obtain rfl : i = 1 := Fin.ext v
    rw [h.2.1]; decide
  · obtain rfl : i = 2 := Fin.ext v
    rw [h.2.2]; decide

omit [Kernel.Proofs.NetworkConfig] in
theorem Small.frame {m n : Ram} (h : Small m) {P : Addr → Prop} (f : Frame P m n)
    (keep : ∀ i : Fin 16, i.val < 3 → ∀ p, Own i p → P p) : Small n := by
  intro i lt
  rw [Own.load f (keep i lt)]
  exact h i lt

omit [Kernel.Proofs.NetworkConfig] in
theorem Own.initial {i : Fin 16} {p : Addr} (hp : Own i p) (small : i.val < 3) : InitialBytes p := by
  unfold Own Window at hp
  unfold InitialBytes
  omega

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b model : PlatformState} {i : Nat} {r : Role} {x y t start : View}

structure Done (w : InitialWorld) (r : Role) (x y : View) : Prop where
  role : RoleInstalled w r x y
  own : word y.ram r.slot = 0
  image : ∃ t, MappedImage w r x t ∧ Frame (ProgramKeep r.slot) t.ram y.ram

theorem load (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (called : RoleValidation w r x y) (own : word y.ram r.slot = 0)
    (mt : LoaderBoundary.Matches y (view b)) (fr : Frame (Resume.StableByte w) y.ram b.cpu.external) :
    Resume.Plan e sig (ColdEvidence.controlled w e sig) i b (fun _ c =>
      Arrival w e b (fun u => MappedImage w r x u ∧ word u.ram r.slot = 0) c) := by
  have proof := validateEntry linked.cpu.world called.1 called.2 own
  refine ColdEvidence.append (ColdEvidence.high he linked strings proof mt fr).plan ?_
  rintro k u l next ready ⟨ret,entry,pre⟩ same frame
  exact (ColdEvidence.high he next ready (stackMap next.cpu.world ret entry pre) same frame).plan

theorem install (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (called : RoleValidation w r x y) (own : word y.ram r.slot = 0)
    (mt : LoaderBoundary.Matches y (view b)) (fr : Frame (Resume.StableByte w) y.ram b.cpu.external) :
    Resume.Plan e sig (ColdEvidence.controlled w e sig) i b
      (fun _ c => Arrival w e b (Done w r x) c) := by
  refine ColdEvidence.append (load he linked strings called own mt fr) ?_
  rintro k u t next ready ⟨mapped,pre⟩ same frame
  obtain ⟨n,proof⟩ := commit next.cpu.world mapped.mapped
  have run := Journal.follow_commit (k := k) (sig := sig) (i := r.slot)
    (Q := fun z => RoleInstalled w r x z ∧ Frame (Own r.slot) t.ram z.ram)
    he next proof same frame (RoleWrites.safe next.cpu.world)
  apply (ColdEvidence.finish ready same run).plan.weaken
  intro j c arrived
  apply arrived.weaken
  rintro z ⟨⟨role,f⟩,program⟩
  exact ⟨role,(Own.load f (fun _ hp => hp)).trans pre,t,mapped,program⟩

theorem beginRole (r : Role) (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (pc : x.pc = r.start) (sp : x.regs[4] = 0x123ffd0)
    (d : RoleData w r.slot.val x.ram)
    (mt : LoaderBoundary.Matches x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external) :
    Resume.Plan e sig (ColdEvidence.controlled w e sig) i b
      (fun _ c => Arrival w e b (Done w r x) c) := by
  have proof := prepare r pc sp d
  refine ColdEvidence.append (ColdEvidence.low he linked strings proof mt fr).plan ?_
  rintro k u v next ready ⟨called,own⟩ same frame
  exact install (r := r) (x := x) he next ready called own same frame

def Image (w : InitialWorld) (model : PlatformState) (start t : View) : Prop :=
  ServiceImage w model start t ∧ Values t.ram

theorem atCore {u : View} (service : Done w .service x y) (tools : Done w .tools y t)
    (core : Done w .core t u) : word u.ram 0 = 0 ∧ word u.ram 1 = 0 ∧ word u.ram 2 = 0 := by
  have keep (a : Fin 16) (k : Fin 16) (ne : a ≠ k) : ∀ p, Own a p → AcrossRole k p :=
    fun _ hp => Own.across ne hp
  refine ⟨?_,?_,?_⟩
  · refine (Own.load core.role.frame (keep 0 2 (by decide))).trans ?_
    exact (Own.load tools.role.frame (keep 0 1 (by decide))).trans service.own
  · exact (Own.load core.role.frame (keep 1 2 (by decide))).trans tools.own
  · exact core.own

omit [Kernel.Proofs.NetworkConfig] in
theorem directoryWord {u v : View} (d : Directory u v) : word v.ram 1 = 3 := by
  have addr : proc 1 + 724 = (0x20d874#64 : Addr) := by
    apply BitVec.eq_of_toNat_eq
    have := proc_nat 1
    have sum : (proc 1 + 724).toNat = (proc 1).toNat + 724 := addr_sum _ 724 (by omega)
    rw [sum,this]
    rfl
  change memLoad v.ram (proc 1 + 724) 32 = 3
  rw [d.ram,addr]
  exact read_back _ _ _ (by decide) (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem values {u v z : View} (at0 : word u.ram 0 = 0) (at2 : word u.ram 2 = 0)
    (d : Directory u v) (b : Handoff v z) : Values z.ram := by
  have pipes (a : Fin 16) : ∀ p, Own a p → PipeKeep p := fun _ hp => Own.pipes hp
  have dir (a : Fin 16) (ne : a.val ≠ 1) : ∀ p, Own a p → DirectoryKeep p :=
    fun _ hp => Own.directory ne hp
  refine ⟨?_,?_,?_⟩
  · exact ((Own.load b.frame (pipes 0)).trans (Own.load d.frame (dir 0 (by decide)))).trans at0
  · exact (Own.load b.frame (pipes 1)).trans (directoryWord d)
  · exact ((Own.load b.frame (pipes 2)).trans (Own.load d.frame (dir 2 (by decide)))).trans at2

theorem console (hw : valid w) (entered : LoaderBoundary.Launch w model start x)
    (dir : FsRun.WorkDir start.ram) (service : Done w .service x y)
    (tools : Done w .tools y t) {u : View} (core : Done w .core t u) :
    LoaderBoundary.Direction.LowGuard 2814 u (Image w model start) := by
  have h := three_roles service.role tools.role core.role
  have zero := atCore service tools core
  apply LoaderBoundary.Direction.LowGuard.ofDirect
  apply (Journal.console_kept h (entered.workDir dir)).weaken
  rintro z ⟨ready,q,d,b⟩
  obtain ⟨a,⟨l,validated,entry,kept⟩,keep⟩ := service.image
  obtain ⟨after,stack,out,post,fetch⟩ := from_elf hw kept keep tools.role core.role d b
  exact ⟨⟨x,entered,ready,l,after,stack,validated,entry,out,post,fetch⟩,
    values zero.1 zero.2.2 d b⟩

theorem throughRoles (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (entered : LoaderBoundary.Launch w model start x)
    (dir : FsRun.WorkDir start.ram) (called : RoleValidation w .service x y)
    (own : word y.ram Role.service.slot = 0)
    (mt : LoaderBoundary.Matches y (view b)) (fr : Frame (Resume.StableByte w) y.ram b.cpu.external) :
    Resume.Plan e sig (ColdEvidence.controlled w e sig) i b
      (fun _ c => Arrival w e b (Image w model start) c) := by
  refine ColdEvidence.append (install he linked strings called own mt fr) ?_
  intro k a s linkS strS svc mtS frS
  refine ColdEvidence.append (beginRole .tools he linkS strS svc.role.pc
    svc.role.sp svc.role.data mtS frS) ?_
  intro l c t linkT strT tools mtT frT
  refine ColdEvidence.append (beginRole .core he linkT strT tools.role.pc
    tools.role.sp tools.role.data mtT frT) ?_
  intro m d u linkC strC core mtC frC
  exact (ColdEvidence.low he linkC strC
    (console linkC.cpu.world entered dir svc tools core) mtC frC).plan

section Launch
variable {a : PlatformState} {reg : Regs}

theorem launchValidate (hb : Booted pin w e a) (start : Registry.LoaderStart w a b.cpu.external)
    (h : HighCert.Ready w e b) (pc : b.cpu.RIP = 0x208f12) (sp : b.cpu.GPR[4] = 0x123fe90)
    (saved : NicExec.Saved reg b.cpu.external) (bp : reg[5] = 0x123fff0)
    (mem : Registry.BootMemory b.cpu.external) (fs : FsRun.BootState w b.cpu.external)
    (strings : StringReady b) :
    Resume.PlanCost e sig (ColdEvidence.controlled w e sig) 6341 i b
      (fun _ c => Arrival w e b (fun z => ∃ y, LoaderBoundary.Launch w a (view b) y ∧
        RoleValidation w .service y z ∧ word z.ram Role.service.slot = 0) c) := by
  refine ColdEvidence.appendCost (m := 6330)
    (LoaderBoundary.launchCold hb start h pc sp saved bp strings) ?_
  intro k u y linked ready launched mt fr
  have d := launched.data h.cpu.code mem fs (mt.backed linked.present).direct
  have init := prepare .service launched.pc launched.sp d
  exact ColdEvidence.low hb.2.1 linked ready
    (init.weaken fun _ post => ⟨y,launched,post.1,post.2⟩) mt fr

end Launch

section Handoff
open LoaderBoundary (AtHandoff)
variable {a c : PlatformState} {k n : Nat} {reg : Regs} {up : Bool}

theorem Image.small (arrived : Arrival w e b (Image w model (view b)) c) :
    Small c.cpu.external := by
  obtain ⟨⟨linked,_,_,⟨_,vals⟩,_,fr⟩,_⟩ := arrived
  refine vals.small.frame fr ?_
  intro j lt p hp
  exact InitialBytes.stable linked.cpu.world (Own.initial hp lt)

variable (exit : BootPair.Reported w e sig model reg up k n a i b)
include exit

theorem imagePlan (hb : Booted pin w e model) (bp : reg[5] = 0x123fff0)
    (strings : StringReady b) :
    Resume.Plan e sig (ColdEvidence.controlled w e sig) i b
      (fun _ c => Arrival w e b (Image w model (view b)) c) := by
  have first := launchValidate (sig := sig) (i := i)
    hb exit.kept.roles.loader exit.ready exit.done.restored.pc exit.done.restored.sp
    exit.saved bp exit.kept.roles.memory exit.kept.fs strings
  refine ColdEvidence.append first.plan ?_
  rintro j c y linked ready ⟨x,entered,validation,own⟩ mt fr
  exact throughRoles hb.2.1 linked ready entered exit.kept.dir validation own mt fr

theorem handoff (hb : Booted pin w e model) (bp : reg[5] = 0x123fff0)
    (strings : StringReady b) (before : PC.Before (traceWith e sig model) i)
    (prior : UserRun.TableFrame model b) :
    Resume.Plan e sig (Assembly.Tick w e sig model) i b (fun j c =>
      AtHandoff w e sig model i b j c ∧ Small c.cpu.external) := by
  apply (ColdEvidence.handoff hb.1 (imagePlan exit hb bp strings)
    exit.kept.roles.domain exit.kept.staging (fun _ h => h.1.console.handoff)
    exit.done.pos.atIndex exit.done.pos.covered before prior).weaken
  rintro j c ⟨arr,call,rest,span,covered,atJ,pc,tables⟩
  exact ⟨⟨arr.weaken (fun _ h => h.1),call,rest,span,covered,atJ,pc,tables⟩,Image.small arr⟩

end Handoff

end Kernel.Proofs.Direct.RoleLoader.Cwd
