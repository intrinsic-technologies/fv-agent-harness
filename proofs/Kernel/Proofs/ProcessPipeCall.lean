import Kernel.Proofs.FsRecoverySysCloseRetains
import Kernel.Proofs.DwordCompareWritePaths
import Kernel.Spec.Guarantees.ProcessView.Calls

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber openFile)
open Kernel.Proofs.KernelObjects.Ramfs (ofKind ofObj)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (file_fields)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {s : TraceStates} {j l t k : Nat} {p : Rings.Pipe} {write : Bool}
  {i u : Slot} {x : View} {sp ret : Addr} {a : KernelArtifact} {xs ys : List UInt8}

def row (p : Rings.Pipe) : Fin 16 := ⟨p.val, by omega⟩

def selected (m : Ram) (i : Slot) (fd : Addr) (p : Rings.Pipe) (write : Bool) : Prop :=
  ∃ (d : Fin 32) (o : Fin 128), fd = bump d.val ∧
    slotNumber m i d = o.val+1 ∧ ofKind m o.val = (if write then 4 else 3) ∧
    (ofObj m o.val).toNat = p.val

theorem fields (m : Ram) (o : Fin 128) :
    (ofKind m o.val).toNat =
      (ramReadU32 m (Transport.openFileAddr link o.val + 4)).toNat ∧
    (ofObj m o.val).toNat =
      (ramReadU32 m (Transport.openFileAddr link o.val + 8)).toNat := by
  have h := file_fields m o (idx := o.val+1) rfl
  rw [FsRun.file_read, FsRun.fileKind, FsRun.object, Nat.add_sub_cancel] at h
  exact h

theorem selectedOfEndpoint (h : Endpoint s i j p write) :
    selected (s j).cpu.external i (s j).cpu.GPR[7] p write := by
  obtain ⟨_,d,o,fd,⟨slot,_⟩,kind,obj⟩ := h
  obtain ⟨tag,num⟩ := fields (s j).cpu.external o
  refine ⟨d,o,BitVec.eq_of_toNat_eq ?_, (FsRun.slot_read _ _ _).trans slot,
    BitVec.eq_of_toNat_eq ?_,num.trans obj⟩
  · rw [bump,addr_nat (by omega : d.val < 2^64)]
    exact fd.symm
  · rw [tag,kind]
    cases write <;> rfl

theorem endpointOfSelected (boot : Transport.bootPipe link s j p.val)
    (bal : FsRun.Balanced (s j).cpu.external)
    (h : selected (s j).cpu.external i (s j).cpu.GPR[7] p write) :
    Endpoint s i j p write := by
  obtain ⟨d,o,fd,slot,kind,obj⟩ := h
  obtain ⟨tag,num⟩ := fields (s j).cpu.external o
  rw [FsRun.slot_read] at slot
  refine ⟨boot,d,o,?_,⟨slot,bal.holds i d o slot⟩,?_,num.symm.trans obj⟩
  · rw [fd,bump,addr_nat (by omega : d.val < 2^64)]
  · apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    rw [kind] at tag
    cases write <;> exact tag.symm

theorem writeSelected (path : SlotModel.DwordCompare.Write.PipePath i sp ret x (row p)) :
    selected x.ram i x.regs[6] p true := path.live

def owner (p : Rings.Pipe) (write : Bool) : Slot :=
  let n := 2*p.val + scalar write + 1
  if n = 1 ∨ n = 4 then 0 else if n = 5 ∨ n = 8 then 1 else 2

theorem ownerOfEndpoint (top : Transport.pipeChannelTopology link s j)
    (alive : Transport.live link (s j) i) (h : Endpoint s i j p write) :
    i = owner p write := by
  obtain ⟨boot,d,o,_,⟨slot,_⟩,kind,obj⟩ := h
  have rights := top.2 i d alive
  dsimp only at rights
  rw [slot,Nat.add_sub_cancel,kind,obj] at rights
  obtain ⟨_,_,_,num,f,src⟩ := (rights (by omega)).2.2
    (by cases write <;> decide) boot
  have roles := FsRun.endpoint_cases src (by omega)
  have eq : o.val+1 = 2*p.val + scalar write + 1 := by
    cases write <;> exact num
  rw [eq] at roles
  unfold owner
  dsimp only
  rcases roles with ⟨hi,hnum⟩ | ⟨hi,hnum⟩ | ⟨hi,hnum⟩
  · rw [ite_eq_left hnum]
    exact hi
  · rw [ite_eq_right (by omega),ite_eq_left hnum]
    exact hi
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact hi

theorem uniqueIssue (h : Issuer a s k t p write xs i j)
    (g : Issuer a s k t p write ys u l)
    (first : i = owner p write) (second : u = owner p write) :
    (i,j) = (u,l) := by
  have eq := first.trans second.symm
  clear first second
  subst u
  have hj := h.order.2
  have hl := g.order.2
  have jl : ¬ j < l := fun lt => h.waiting l lt (by omega) ⟨g.call.1,g.call.2.1⟩
  have lj : ¬ l < j := fun lt => g.waiting j lt (by omega) ⟨h.call.1,h.call.2.1⟩
  rw [show j = l by omega]

end Kernel.Proofs.Direct.ProcessPipeCall
