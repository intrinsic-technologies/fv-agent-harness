import Kernel.Proofs.UserAccessSpan

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open X86.Machine.Bindings.PhysicalAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

abbrev Stores := List (Addr × UInt8)

def Confined (i : Fin 16) (ops : Stores) : Prop :=
  ∀ x ∈ ops, (c6iMetalLayout.slotRange i).contains x.1

def storeBytes (ops : Stores) (b : Uart.Bus) : Uart.Bus :=
  ops.foldl (fun m x => PhysicalMemory.write m x.1 x.2) b

def writes (p : Address_Translation) {n : Nat} (v : BitVec n) : Stores :=
  (List.range (n/8)).map (fun j =>
    (physicalByteAddress p j,UInt8.ofNat (v.toNat >>> (8 * j))))

noncomputable def load (m : Ram) (p : Address_Translation) (n : Nat) : BitVec n :=
  assembleBytes n (n/8) (fun j => memByte m (physicalByteAddress p j))

variable {i : Fin 16} {p : Address_Translation} {n : Nat} {m : Ram}

theorem Span.confined (h : Span i p (n/8)) (v : BitVec n) : Confined i (writes p v) := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  exact h.byte j (List.mem_range.mp hj)

theorem store_writes (b : Uart.Bus) (p : Address_Translation) (v : BitVec n) :
    storeBytes (writes p v) b =
      (List.range (n/8)).foldl (fun r j => PhysicalMemory.write r
        (physicalByteAddress p j) (UInt8.ofNat (v.toNat >>> (8*j)))) b := by
  unfold storeBytes writes
  rw [List.foldl_map]

variable [inst : Bindings] {s : BusCpu}

theorem Span.read (h : Span i p (n/8)) (hn : n % 8 = 0)
    (backed : UserRun.SlotBacked m i) (hw : Attempt inst m i s) :
    (Physical_Mem_Read p n).run s =
      (.ok (load m p n),{s with traceEventsRev := ("isa.memory","load") :: s.traceEventsRev}) := by
  have cpl : X86.Runtime.inRange p.translation_cpl 0 3 = true := by rw [h.cpl]; rfl
  have rd := readBytes_run_nat (exception := Empty) n hn (physicalByteAddress p)
    (fun j => memByte m (physicalByteAddress p j)) s (hw.machine.env.smrr s) (fun j hj => by
      have cell : UserState.Reads i (physicalByteAddress p j) := .inl (h.byte j hj)
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (backed _ (h.byte j hj))
      rw [bus_byte _ _ cell.off_uart, hw.frame _ cell]
      change peek m _ = some ((peek m _).getD 0)
      rw [hx]
      rfl)
  unfold Physical_Mem_Read
  simp only [x86_runtime,pure_bind,cpl]
  apply specM_liftNoSourceException_run
  change (do
    checkTranslation p n
    let value ← readBytes n (physicalByteAddress p)
    X86.Runtime.traceEvent "isa.memory" "load"
    pure value).run s = _
  rw [specM_bind_run _ _ (h.check hn s),specM_bind_run _ _ rd,specM_bind_run _ _ (traceEvent_run s _ _)]
  rfl

theorem Span.write (h : Span i p (n/8)) (hn : n % 8 = 0)
    (backed : UserRun.SlotBacked m i) (hw : Attempt inst m i s) (v : BitVec n) :
    (Physical_Mem_Write p n v).run s =
      (.ok (),{s with external := storeBytes (writes p v) s.external,
                      traceEventsRev := ("isa.memory","store") :: s.traceEventsRev}) := by
  have cpl : X86.Runtime.inRange p.translation_cpl 0 3 = true := by rw [h.cpl]; rfl
  have wr := writeBytes_run (exception := Empty) n hn (physicalByteAddress p) v s
    (hw.machine.env.smrr s) (fun j hj => by
      rw [bus_present,hw.frame _ (.inl (h.byte j hj))]
      exact backed _ (h.byte j hj))
  rw [store_writes]
  unfold Physical_Mem_Write
  simp only [x86_runtime,pure_bind,cpl]
  apply specM_liftNoSourceException_run
  change (do
    checkTranslation p n
    writeBytes n (physicalByteAddress p) v
    X86.Runtime.traceEvent "isa.memory" "store").run s = _
  rw [specM_bind_run _ _ (h.check hn s),specM_bind_run _ _ wr,traceEvent_run]

end Kernel.Proofs.Direct.UserAccess
