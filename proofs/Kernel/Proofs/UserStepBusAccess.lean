import Kernel.Proofs.UserStepBusTranslate
import Kernel.Proofs.UserAccessStores

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open X86.Machine.Bindings.PhysicalAccess
open Kernel.Spec.Machine (AddressSpace)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {a : AddressSpace} {i : Fin 16} {ph : Address_Translation} {va : Addr} {n : Nat}

def Covers (a : AddressSpace) (ph : Address_Translation) (va : Addr) (count : Nat) : Prop :=
  ∀ j < count, a.vaToPa (va + BitVec.ofNat 64 j) = some (physicalByteAddress ph j)

theorem view_write (r : Ram) {x p : Addr} (h : a.vaToPa x = some p) (b : UInt8) :
    PhysicalMemory.write (Kernel.Spec.Machine.View.mk (a := a) r) x b = Kernel.Spec.Machine.View.mk (r.insert p b) := by
  show (match a.vaToPa x with
    | some pa => (⟨r.insert pa b⟩ : Kernel.Spec.Machine.View a)
    | none => ⟨r⟩) = _
  simp only [h]

theorem view_read (r : Ram) {x p : Addr} (h : a.vaToPa x = some p) :
    PhysicalMemory.read (Kernel.Spec.Machine.View.mk (a := a) r) x = peek r p := by
  show (a.vaToPa x).bind (fun pa => r[pa]?) = _
  rw [h]
  rfl

theorem store_ram (cov : Covers a ph va (n/8)) (v : BitVec n) (b : Uart.Bus) :
    (UserAccess.storeBytes (UserAccess.writes ph v) b).ram =
      (memStore (Kernel.Spec.Machine.View.mk (a := a) b.ram) va v).ram := by
  rw [UserAccess.store_writes]
  unfold memStore
  have key : ∀ l : List Nat, (∀ j ∈ l, j < n/8) → ∀ c : Uart.Bus,
      (l.foldl (fun r j => PhysicalMemory.write r (physicalByteAddress ph j)
        (UInt8.ofNat (v.toNat >>> (8*j)))) c).ram =
      (l.foldl (fun m j => PhysicalMemory.write m (va + BitVec.ofNat 64 j)
        (UInt8.ofNat (v.toNat >>> (8*j)))) (Kernel.Spec.Machine.View.mk (a := a) c.ram)).ram := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons j js ih =>
      intro ok c
      simp only [List.foldl_cons]
      rw [ih (fun k hk => ok k (List.mem_cons_of_mem j hk))]
      have bus : (PhysicalMemory.write c (physicalByteAddress ph j)
          (UInt8.ofNat (v.toNat >>> (8*j)))).ram =
          c.ram.insert (physicalByteAddress ph j) (UInt8.ofNat (v.toNat >>> (8*j))) :=
        (bus_put c _ _).1
      rw [bus,view_write _ (cov j (ok j List.mem_cons_self))]
  exact key _ (fun _ => List.mem_range.mp) b

variable [inst : Bindings] {s : BusCpu}

theorem read (h : UserState.Hardware inst i s) (span : UserAccess.Span i ph (n/8))
    (cov : Covers a ph va (n/8)) (hn : n % 8 = 0)
    (backed : UserRun.SlotBacked s.external.ram i) :
    (Physical_Mem_Read ph n).run s =
      (.ok (memLoad (Kernel.Spec.Machine.View.mk (a := a) s.external.ram) va n),
        {s with traceEventsRev := ("isa.memory","load") :: s.traceEventsRev}) := by
  have cpl : X86.Runtime.inRange ph.translation_cpl 0 3 = true := by rw [span.cpl]; rfl
  have rd := readBytes_run_nat (exception := Empty) n hn (physicalByteAddress ph)
    (fun j => memByte (Kernel.Spec.Machine.View.mk (a := a) s.external.ram) (va + BitVec.ofNat 64 j)) s
    (h.machine.env.smrr s) (fun j hj => by
      have cell : UserState.Reads i (physicalByteAddress ph j) := .inl (span.byte j hj)
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (backed _ (span.byte j hj))
      rw [bus_byte _ _ cell.off_uart]
      show _ = some ((PhysicalMemory.read (Kernel.Spec.Machine.View.mk (a := a) s.external.ram)
        (va + BitVec.ofNat 64 j)).getD 0)
      rw [view_read _ (cov j hj),hx]
      rfl)
  unfold Physical_Mem_Read
  simp only [x86_runtime,pure_bind,cpl]
  apply specM_liftNoSourceException_run
  change (do
    checkTranslation ph n
    let value ← readBytes n (physicalByteAddress ph)
    X86.Runtime.traceEvent "isa.memory" "load"
    pure value).run s = _
  rw [specM_bind_run _ _ (span.check hn s),specM_bind_run _ _ rd,
    specM_bind_run _ _ (traceEvent_run s _ _)]
  rfl

end Kernel.Proofs.Direct.UserStepBus
