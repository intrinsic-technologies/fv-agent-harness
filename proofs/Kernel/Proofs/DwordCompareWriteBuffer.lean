import Kernel.Proofs.DwordCompareWritePaths
import Kernel.Proofs.UserCopyRunGuardedLow
import Kernel.Proofs.ProcRecoveryPresent

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {i : Fin 16} {s ptr ret : Addr} {x y z : View}
  {path : Bool} {n : Nat} {J : Addr → UInt8 → Prop}

def size (x : View) := bump (count x.regs[1])
noncomputable def result (x : View) (i : Fin 16) := Direct.UserCopy.Access.result x.ram false i x.regs[2] (size x)

structure Input (i : Fin 16) (s ret : Addr) (x : View) : Prop where
  call : Caller i (s+80) ret x
  area : CopyArea s
  data : Direct.UserMap.LayoutWords x.ram
  tree : UserState.Tree x.ram i
  backing : UserRun.SlotBacked x.ram i
  present : Direct.Present x.ram

theorem sizeBound (x : View) : (size x).toNat ≤ 4096 := by
  rw [size,countNat]
  exact countBound _

theorem bufferArea (x : View) : Inside Workspace kbuf (size x).toNat := by
  have := sizeBound x
  have base : kbuf.toNat = 0x629980 := rfl
  exact ⟨by omega,by omega,fun _ _ _ => .inl (by omega)⟩

theorem CopyArea.lower (h : CopyArea s) : (s-16).toNat + 16 = s.toNat := by
  have := h.lo
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
  simp
  omega

theorem CopyArea.top (h : CopyArea s) : (s+80).toNat = s.toNat+80 := by
  have := h.hi
  exact addr_sum _ 80 (by omega)

theorem Input.frame (h : Input i s ret x) (r : Ready x (s+80) ret ptr (copySite path) y) :
    Frame (fun p => ¬ Window (s.toNat+72) 32 p) x.ram (atCopy path s y).ram := by
  have top := h.area.top
  refine Frame.trans ?_ ((callFrame path y h.area).mono ?_)
  · rw [r.ram]
    apply (stackFrame x h.call.area).mono
    intro p hp
    unfold Window at *
    omega
  · intro p hp
    unfold Window at *
    omega

theorem Input.presentAt (_h : Input i s ret x) (r : Ready x (s+80) ret ptr (copySite path) y) :
    ∀ p, (peek x.ram p).isSome → (peek (atCopy path s y).ram p).isSome :=
  fun p hp => callPresent path s y p (r.held.present p hp)

theorem Input.request (h : Input i s ret x) (r : Ready x (s+80) ret ptr (copySite path) y) :
    UserCopy.Bulk.Request x.ram false i x.regs[2] (size x) s (copyRet path) (atCopy path s y) := by
  have data : Direct.UserMap.LayoutWords y.ram := by
    apply h.data.frame
    apply (r.frame h.call.area).mono
    intro p hp
    unfold Direct.UserMap.layoutArea Window at hp
    unfold belowBuffer
    omega
  have pages : Frame (SlotInit.pages i) x.ram y.ram := by
    rw [r.ram]
    apply (stackFrame x h.call.area).mono
    intro p hp
    have := (BootPT.slot_bounds i).1
    have := h.call.area.hi
    unfold SlotInit.pages Window at hp
    unfold Window
    omega
  have req := copyRequest path h.area (r.proc.trans h.call.proc) data pages
  rw [r.buf,r.bx] at req
  exact req

theorem Input.low (h : Input i s ret x) (r : Ready x (s+80) ret ptr (copySite path) y) :
    UserCopy.Bulk.Low i kbuf (size x) s (atCopy path s y).ram := by
  have pres := h.presentAt r
  have := h.area.lower
  have := h.area.lo
  have := h.area.hi
  have := sizeBound x
  have base : kbuf.toNat = 0x629980 := rfl
  exact UserCopy.Bulk.Low.ofPresent (h.tree.frame (h.request r).frame)
    (fun p hp => pres p (h.backing p hp)) (bufferArea x) (by omega)
    (by unfold Separate; omega) (fun p hp => pres p (h.present p hp))

theorem Input.bytes (h : Input i s ret x) (r : Ready x (s+80) ret ptr (copySite path) y)
    (bytes : Direct.UserCopy.Bulk.Bytes false (atCopy path s y).ram z.ram i x.regs[2] kbuf (size x).toNat) :
    Direct.UserCopy.Bulk.Bytes false x.ram z.ram i x.regs[2] kbuf (count x.regs[1]) := by
  have fr := h.frame r
  have hi := h.call.area.hi
  have top := h.area.top
  have tables : Frame (c6iMetalLayout.slotTables i).contains x.ram (atCopy path s y).ram := by
    apply fr.mono
    intro p hp
    have lo := Nat.le_trans (BootPT.slot_bounds i).1 hp.1
    unfold Window
    omega
  intro j hj
  obtain ⟨p,map,read⟩ := bytes j (by rw [size,countNat]; exact hj)
  have lo := Direct.UserCopy.Bulk.slot_high (userByteAddress_in_slot map)
  have same : walkUserVa (atCopy path s y).ram (c6iMetalLayout.slotPml4 i) (x.regs[2].toNat+j) =
      walkUserVa x.ram (c6iMetalLayout.slotPml4 i) (x.regs[2].toNat+j) :=
    h.tree.holds.walk_frame tables _ _ _ _
  unfold userByteAddress at map
  rw [same] at map
  exact ⟨p,map,read.trans (fr p (by unfold Window; omega))⟩

theorem guardBacking {D : Addr → Prop} {Q : View → Prop}
    (h : HighCert.Guarded w D J n x Q) :
    HighCert.Guarded w D J n x (fun y => Q y ∧
      ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome) := by
  induction h with
  | done q => exact .done ⟨q,fun _ hp => hp⟩
  | @step _ u _ _ op origin pub ip g _ ih =>
    exact .step origin pub ip g fun sample log => (ih sample log).weaken fun _ r =>
      ⟨r.1,fun p hp => r.2 p (Direct.ProcRecovery.effectBacked u (op.eval u sample) p hp)⟩

def BufferPost (x : View) (i : Fin 16) (s ret ptr : Addr) (path : Bool) (z : View) : Prop :=
  ∃ y, Ready x (s+80) ret ptr (copySite path) y ∧
    Direct.UserCopy.Bulk.Result false i x.regs[2] kbuf (size x) s (copyRet path) (atCopy path s y) z ∧
    ∀ p, (peek x.ram p).isSome → (peek z.ram p).isSome

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem buffer (hw : valid w) (h : Input i s ret x)
    (start : Cert n x (Ready x (s+80) ret ptr (copySite path))) :
    ∃ cost, ∀ {J}, Direct.HighCert.Protects w J →
      HighCert.Guarded w (fun _ => False) J cost x (BufferPost x i s ret ptr path) := by
  obtain ⟨m,run⟩ := UserCopy.Bulk.guarded_low hw x.ram false i x.regs[2] (size x)
  refine ⟨n+(3+m),?_⟩
  intro J safe
  refine HighCert.Guarded.bind (HighCert.Guarded.ofDirect start) ?_
  intro y r
  refine HighCert.Guarded.bind (HighCert.Guarded.ofDirect (toCopy r.pc r.held.sp h.area)) ?_
  rintro u rfl
  have proof := run (D := fun _ => False) (q := kbuf) (h.request r)
    (by simp [Direct.UserCopy.Bulk.user,atCopy]) (fun _ _ => h.low r) safe (by intro e; contradiction)
  exact (guardBacking proof).weaken fun _ q => ⟨y,r,q.1,fun p hp => q.2 p (h.presentAt r p hp)⟩

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
