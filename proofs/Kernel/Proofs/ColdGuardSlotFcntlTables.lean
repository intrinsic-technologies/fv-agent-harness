import Kernel.Proofs.ColdGuardSlotFcntlBalance
import Kernel.Proofs.FsRunHandoff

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

open Kernel.Proofs.Direct.FsRun (file_read pipe_nat slot_read Metadata BootState)
open Kernel.Proofs.SymbolRegions (fdInvSupport)
open Kernel.Spec.World (InitialWorld)

variable {x : View} {p : Fin 16} {ret : Addr} {r : Ram} {a : Action}

theorem Updates.kind (u : Updates x p ret r a) (j : Fin 128) :
    (openFile r j).kind = (openFile x.ram j).kind := by
  rw [file_read,file_read]
  exact congrArg BitVec.toNat (u.field j 4 (by decide) (.inl (by decide)))

theorem Updates.obj (u : Updates x p ret r a) (j : Fin 128) :
    (openFile r j).obj = (openFile x.ram j).obj := by
  rw [file_read,file_read]
  exact congrArg BitVec.toNat (u.field j 8 (by decide) (.inl (by decide)))

theorem Updates.pipeWord (u : Updates x p ret r a) (i : Fin 16) (off : Nat) (hi : off ≤ 16) :
    memLoad r (Linked.pipeField i.val off) 32 = memLoad x.ram (Linked.pipeField i.val off) 32 := by
  rw [Direct.FsRun.linked_pipe]
  have base := pipe_nat i.isLt
  apply u.above.load
  unfold Inside
  rw [addr_sum _ _ (by omega)]
  exact ⟨by omega,by omega,fun _ _ _ => ⟨by omega,by omega⟩⟩

theorem Updates.pipe (u : Updates x p ret r a) (i : Fin 16) :
    pipeHeader r i = pipeHeader x.ram i := by
  rw [Linked.pipeHeader_eq,Linked.pipeHeader_eq,u.pipeWord i 0 (by decide),
    u.pipeWord i 4 (by decide),u.pipeWord i 8 (by decide),u.pipeWord i 12 (by decide),
    u.pipeWord i 16 (by decide)]

theorem Updates.ends (u : Updates x p ret r a) (bal : Balanced x.ram) (e : Ends x.ram) :
    Ends r :=
  e.keep (fun j => ⟨u.liveRefs bal j,u.kind j,u.obj j⟩) fun i => by rw [u.pipe]; simp

theorem Updates.slot (u : Updates x p ret r a) (tables : FdTables x.ram) (i : Fin 16) (d : Fin 32) :
    slotNumber r i d ≤ 128 := by
  obtain ⟨src,w⟩ := u.aliasOf i d
  rw [slot_read,w.number,← slot_read]
  exact tables.slots i src

theorem Updates.excludes (u : Updates x p ret r a) (n : Nat) (old : ExcludesAt n x.ram) :
    ExcludesAt n r := by
  intro j
  rw [u.kind,u.obj]
  exact old j

theorem Updates.tables (u : Updates x p ret r a) (bal : Balanced x.ram) (old : FdTables x.ram) :
    FdTables r := by
  refine ⟨?_,u.slot old,?_,?_,fun n hn => u.excludes n (old.fileExclusion n hn)⟩
  · have bounds : ∀ t ∈ fdInvSupport,
        0x20d210 ≤ t.start ∧ t.start + t.size ≤ 0x222ae0 := by decide +kernel
    intro t ht j hj
    have := bounds t ht
    refine u.present _ (Workspace.input (.inl ?_)) (old.present t ht j hj)
    rw [addr_nat (by omega)]
    omega
  · intro j nz
    rw [u.kind,u.obj]
    exact old.objects j fun zero => nz ((u.liveRefs bal j).mpr zero)
  · intro i
    rw [u.pipe]
    exact old.pipes i

theorem Updates.metadata (u : Updates x p ret r a) : Frame Metadata x.ram r := by
  intro q h
  rcases h with data | region
  · unfold Window at data
    apply u.inputs
    refine ⟨.inr (.inr (.inl ⟨by omega,by omega⟩)),?_⟩
    cases u.change with
    | reply => trivial
    | setfd src =>
      have addr := slot_nat p src.small
      have flag := flag_nat p src.small
      change q ≠ flagAddr p x.regs[6]
      intro eq
      rw [eq] at data
      omega
    | dup d src found =>
      have addr := slot_nat p found.upper
      have ref := ref_nat src.valid
      have low := src.stack.lower
      change outsideDup x p d q
      unfold outsideDup Window
      omega
  · exact u.above q ⟨by omega,by omega⟩

theorem Updates.boot {w : InitialWorld} (u : Updates x p ret r a) (bal : Balanced x.ram)
    (old : FdTables x.ram) (boot : BootState w x.ram) : BootState w r :=
  boot.tables u.metadata (u.tables bal old)

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
