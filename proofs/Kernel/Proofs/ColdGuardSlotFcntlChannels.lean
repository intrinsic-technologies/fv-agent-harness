import Kernel.Proofs.ColdGuardSlotFcntlTables
import Kernel.Proofs.ProcessRunFrame

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRun (lm Balanced Ends)
open Kernel.Proofs.Direct.FsRecovery (descriptor_nat descriptor_reads reference_count reference_nat)

open Kernel.Proofs.Direct.FsRun (ChannelPath Channels Descriptor PipeRight Owners marked)
open Kernel.Proofs.Direct.ProcessRun (RoleBytes Roles)
open Kernel.Spec.Statement

variable {x : View} {p i : Fin 16} {ret : Addr} {r : Ram} {a : Action}

theorem Updates.roles (u : Updates x p ret r a) : Frame RoleBytes x.ram r := by
  refine u.inputs.mono ?_
  intro q role
  refine ⟨.inl (ProcessRun.role_workspace role),?_⟩
  obtain ⟨j,h⟩ := role
  unfold Window at h
  cases u.change with
  | reply => trivial
  | setfd src =>
    have small := src.small
    have base := slot_nat p small
    have flag := flag_nat p small
    change q ≠ flagAddr p x.regs[6]
    intro eq
    rw [eq] at h
    by_cases prior : j.val ≤ p.val <;> omega
  | dup d src found =>
    have small := found.upper
    have addr := slot_nat p small
    have ref := ref_nat src.valid
    have low := src.stack.lower
    change outsideDup x p d q
    unfold outsideDup Window
    by_cases prior : j.val ≤ p.val <;> omega

theorem Updates.readField (u : Updates x p ret r a) (j : Fin 128)
    (off : Nat) (lo : 4 ≤ off) (hi : off + 4 ≤ 24) :
    ramReadU32 r (openFileAddr lm j.val + BitVec.ofNat 64 off) =
      ramReadU32 x.ram (openFileAddr lm j.val + BitVec.ofNat 64 off) := by
  apply LoaderSpan.word32 u.fixed
  intro t ht
  change Fcntl.fixed x p a
    (BitVec.ofNat 64 (0x211d60+24*j.val) + BitVec.ofNat 64 off + BitVec.ofNat 64 t)
  rw [← BitVec.ofNat_add,← BitVec.ofNat_add]
  unfold Fcntl.fixed
  have addr := addr_nat (n := 0x211d60+24*j.val+off+t) (by omega)
  refine ⟨by omega,by omega,?_⟩
  intro _ _ ok
  have base := ref_nat ok
  unfold Window
  omega

variable {s : TraceStates} {k l : Nat} {owner : Owners} {n kind obj : Nat} {old new : UInt32}

theorem transferMarker (right : PipeRight s k owner i old n kind obj)
    (marker : marked old → marked new) : PipeRight s k owner i new n kind obj := by
  rcases right with ⟨boot,orig,exec,bit,idx,src⟩ | nonboot
  · exact .inl ⟨boot,orig,exec,marker bit,idx,src⟩
  · exact .inr nonboot

theorem Updates.channels (u : Updates (view (s k)) p ret (s l).cpu.external a)
    (bal : Balanced (s k).cpu.external) (old : Channels s k owner)
    (seen : ∃ t ≤ k, (s t).cpu.CPL = 3) (le : k ≤ l)
    (path : ChannelPath s k l) (roles : Roles s l) : Channels s l owner := by
  intro i d alive
  have prior := ProcessRun.live_before (ProcessRun.role_eq (b := s k) (c := s l)
    u.roles i (by decide) (by decide)) alive
  obtain ⟨src,link⟩ := u.aliasOf i d
  change Alias (s k).cpu.external (s l).cpu.external i d src at link
  have h := old i src prior
  unfold Descriptor at h ⊢
  dsimp only at h ⊢
  rw [link.number]
  intro nz
  obtain ⟨small,_,pipe⟩ := h nz
  let j : Fin 128 := ⟨(ramReadU16 (s k).cpu.external (fdAddr lm i src)).toNat-1,by omega⟩
  have num : (ramReadU16 (s l).cpu.external (fdAddr lm i d)).toNat = j.val+1 := by
    rw [link.number]
    dsimp only [j]
    omega
  have kind : ramReadU32 (s l).cpu.external (openFileAddr lm j.val+4) =
      ramReadU32 (s k).cpu.external (openFileAddr lm j.val+4) := u.readField j 4 (by decide) (by decide)
  have object : ramReadU32 (s l).cpu.external (openFileAddr lm j.val+8) =
      ramReadU32 (s k).cpu.external (openFileAddr lm j.val+8) := u.readField j 8 (by decide) (by decide)
  rw [kind,object]
  refine ⟨small,(u.balanced bal).holds i d j num,?_⟩
  intro tag
  have kept := (pipe tag).retain seen le (path.skips i) (fun boot => path.keeps boot)
    (fun orig => (roles.boot i alive orig.1).1)
  exact transferMarker kept link.marker

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
