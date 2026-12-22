import Kernel.Proofs.RoleLoaderStart
import Kernel.Proofs.RoleLoaderArgLoad
import Kernel.Proofs.FsRunHandoff

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure RoleData (w : InitialWorld) (k : Nat) (m : Ram) : Prop where
  images : Registry.Images w m
  rows : Registry.Loading k m
  layout : UserMap.LayoutWords m
  counters : Counters m (BitVec.ofNat 32 (k+1))
  code : Immutable m
  memory : Registry.BootMemory m
  fs : FsRun.BootState w m
  present : Present m

def Common (p : Addr) : Prop :=
  (0x200000 ≤ p.toNat ∧ p.toNat < 0x20d1f4) ∨
  (0x20d1f8 ≤ p.toNat ∧ p.toNat < 0x20d1fc) ∨
  (0x222ae0 ≤ p.toNat ∧ p.toNat < 0x629300) ∨ Area p

variable {w : InitialWorld} {r : Role} {x y : View} {m n : Ram} {p : Addr} {k j : Nat}

theorem role_data (h : Registry.LoaderInputs w m) (code : Immutable m)
    (mem : Registry.BootMemory m) (fs : FsRun.BootState w m) (pres : Present m) :
    RoleData w 0 m :=
  ⟨h.images,h.loading,h.layout,h.counters,code,mem,fs,pres⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem common_metadata (hp : FsRun.Metadata p) : Common p := by
  unfold FsRun.Metadata Window at hp
  unfold Common
  omega

theorem RoleData.transport (d : RoleData w k m)
    (f : Frame (fun p => Common p ∧ ¬ Window 0x222b00 4 p) m n)
    (rows : Registry.Loading j n) (memory : Registry.BootMemory n)
    (fs : FsRun.BootState w n) (pres : Present n) : RoleData w j n := by
  refine ⟨d.images.frame (f.mono ?_),rows,d.layout.frame (f.mono ?_),
    ⟨(f.load ?_).trans d.counters.current,rows.next,(f.load ?_).trans d.counters.owner⟩,
    d.code.frame (f.mono ?_),memory,fs,pres⟩
  · intro p hp
    exact ⟨.inr (.inr (.inr hp)),by unfold Area at hp; unfold Window; omega⟩
  · intro p hp; unfold UserMap.layoutArea Window at hp; unfold Common Window; omega
  · simp [Inside,Common,Window]; intros; omega
  · simp [Inside,Common,Window]; intros; omega
  · intro p hp; unfold imm inText inRO at hp; unfold Common Window; omega

theorem RoleData.frame (d : RoleData w k m) (f : Frame Common m n)
    (rows : Registry.Loading k n) (memory : Registry.BootMemory n)
    (pres : Present n) : RoleData w k n :=
  d.transport (f.mono fun _ hp => hp.1) rows memory
    (d.fs.tables (f.mono fun _ => common_metadata) (rows.files.fd_tables pres)) pres

omit [Kernel.Proofs.NetworkConfig] in
theorem init_common (r : Role) (hp : Common p) : BeforeValidate r p := by
  have := proc_nat r.slot
  unfold Common Area at hp
  unfold BeforeValidate Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Validating.filesystem (c : Validating w r x y) (fs : FsRun.BootState w x.ram)
    (pres : Present y.ram) : FsRun.BootState w y.ram := by
  obtain ⟨m,pre,post⟩ := c.refs
  have before : Frame FsRun.Metadata x.ram m :=
    pre.mono fun _ hp => init_common r (common_metadata hp)
  have after : Frame FsRun.Metadata (rootRef m) y.ram :=
    post.mono fun _ hp => init_common r (common_metadata hp)
  exact (fs.root (memLoad m 0x222b00 32 + 1)).tables
    ((before.storeBoth _ _).trans after) (c.loading.files.fd_tables pres)

theorem Validating.data (c : Validating w r x y) (d : RoleData w r.slot.val x.ram)
    (pres : Present y.ram) : RoleData w (r.slot.val+1) y.ram := by
  refine d.transport (c.frame.mono fun _ hp => ⟨init_common r hp.1,hp.2⟩) c.loading
    (d.memory.frame (c.frame.mono ?_)) (c.filesystem d.fs pres) pres
  intro p hp
  have := Registry.boot_bounds hp
  have := proc_nat r.slot
  unfold ValidateKeep BeforeValidate Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem preserve_present {Q : View → Prop} (h : LoaderBoundary.Cert k x Q)
    (pres : Present x.ram) : LoaderBoundary.Cert k x (fun y => Q y ∧ Present y.ram) := by
  induction h with
  | done p => exact .done ⟨p,pres⟩
  | @issue _ u _ _ op site ip g _ ih =>
    exact .issue site ip g fun s => ih s fun a ha =>
      ProcRecovery.effectBacked u (op.eval u s) a (pres a ha)

theorem prepare_role (r : Role) (pc : x.pc = r.start) (sp : x.regs[4] = 0x123ffd0)
    (d : RoleData w r.slot.val x.ram) : LoaderBoundary.Cert 6330 x
      (fun y => Validating w r x y ∧ RoleData w (r.slot.val+1) y.ram) := by
  have h := start_image r pc sp (d.images r) d.layout d.code d.rows
  exact (preserve_present h d.present).weaken fun _ out => ⟨out.1,out.1.data d out.2⟩

end Kernel.Proofs.Direct.RoleLoader
