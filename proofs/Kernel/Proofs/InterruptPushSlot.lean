import Kernel.Proofs.InterruptFrame
import Kernel.Proofs.Masked
import Kernel.Proofs.Descriptors

namespace Kernel.Proofs.Direct.InterruptPush
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {s : BusCpu}

def write (s : BusCpu) (a v : Addr) : BusCpu :=
  { stackAccess s with external := memStore s.external a v }

abbrev InFrame (a : Addr) : Prop :=
  0x1208fd8 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x1209000

theorem destination (a : Addr) (bounds : 0x1208fe0 ≤ a.toNat ∧ a.toNat ≤ 0x1209000) :
    InFrame (a - 8) := by
  unfold InFrame
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 8 ≤ a.toNat; omega)]
  change 0x1208fd8 ≤ a.toNat - 8 ∧ a.toNat - 8 + 8 ≤ 0x1209000
  omega

theorem write_fixed (s : BusCpu) (a v : Addr) : fixedPart (write s a v) = fixedPart s := rfl

theorem write_ss (s : BusCpu) (a v : Addr) : (write s a v).SS = s.SS := rfl

theorem write_external (s : BusCpu) (a v : Addr) :
    (write s a v).external = memStore s.external a v := rfl

theorem write_word (s : BusCpu) (a v : Addr) :
    WordAt (write s a v).external.ram a v :=
  BusMemory.store_word _ _ _

theorem write_journal (s : BusCpu) (a v : Addr) :
    (write s a v).external.storesRev.reverse =
      s.external.storesRev.reverse ++ BusMemory.entries a v :=
  BusMemory.chronological _ _ _

theorem write_status (s : BusCpu) (a v : Addr) :
    (write s a v).external.status = s.external.status :=
  BusMemory.status _ _ _

theorem write_quiet (s : BusCpu) (a v : Addr) (bounds : InFrame a) :
    (write s a v).external.writesRev = s.external.writesRev :=
  (BusMemory.exact_log s.external a v (by unfold InFrame at bounds; omega)).2

theorem write_oracle (s : BusCpu) (a v : Addr) :
    (write s a v).oracle = oracleSkip s.oracle 336 := rfl

theorem write_trace (s : BusCpu) (a v : Addr) :
    (write s a v).traceEventsRev = ("isa.memory", "store") :: s.traceEventsRev := rfl

theorem write_frame (s : BusCpu) (a v : Addr) (bounds : InFrame a) :
    Frame (fun p => ¬ NmiFrameBytes awsInterruptProfile p) s.external.ram
      (write s a v).external.ram := by
  rw [write_external]
  apply bus_store_frame
  unfold InFrame at bounds
  refine ⟨by omega,?_⟩
  intro p hp
  rw [InterruptFrame.inside] at hp
  omega

theorem write_descriptors (s : BusCpu) (a v : Addr) (bounds : InFrame a) :
    Frame Descriptors.Area s.external.ram (write s a v).external.ram :=
  (write_frame s a v bounds).mono fun _ hp => hp.off_nmi

theorem write_pages (s : BusCpu) (a v : Addr) (bounds : InFrame a) :
    Frame BootPT.area s.external.ram (write s a v).external.ram := by
  apply (write_frame s a v bounds).mono
  intro p hp
  rw [InterruptFrame.inside]
  unfold BootPT.area at hp
  omega

theorem write_backed (back : InterruptFrame.Backed s.external.ram) (a v : Addr) :
    InterruptFrame.Backed (write s a v).external.ram :=
  InterruptFrame.Backed.store (u := s.external) back a v

variable [inst : Bindings]

theorem write_core (hc : EntryCore inst s) (a v : Addr) (bounds : InFrame a) :
    EntryCore inst (write s a v) :=
  hc.transfer (write_fixed s a v) (write_pages s a v bounds)

theorem slot (hc : EntryCore inst s) (back : InterruptFrame.Backed s.external.ram)
    (a v : Addr) (bounds : 0x1208fe0 ≤ a.toNat ∧ a.toNat ≤ 0x1209000) :
    (Push_Stack s.SS a kcs 64 64 v false).run s = (.ok (a - 8 : Addr), write s (a-8) v) := by
  have hw := InterruptFrame.Backed.writable (s := s) back (a-8) (destination a bounds)
  have push := pushStack_run_data s hc.flat hc.stack a v hw false
  rw [hc.cs] at push
  exact push

theorem slot_eq (hc : EntryCore inst s) (back : InterruptFrame.Backed s.external.ram)
    (a p v : Addr) (bounds : 0x1208fe0 ≤ a.toNat ∧ a.toNat ≤ 0x1209000)
    (eq : a - 8 = p) {ss : Segment} (hs : s.SS = ss) :
    (Push_Stack ss a kcs 64 64 v false).run s = (.ok p, write s p v) := by
  rw [← hs,← eq]
  exact slot hc back a v bounds

structure SlotFacts (s : BusCpu) (a v : Addr) : Prop where
  core : EntryCore inst (write s a v)
  backed : InterruptFrame.Backed (write s a v).external.ram
  descriptors : Frame Descriptors.Area s.external.ram (write s a v).external.ram
  journal : (write s a v).external.storesRev.reverse =
    s.external.storesRev.reverse ++ BusMemory.entries a v
  quiet : (write s a v).external.writesRev = s.external.writesRev
  status : (write s a v).external.status = s.external.status
  word : WordAt (write s a v).external.ram a v

theorem write_spec (hc : EntryCore inst s) (back : InterruptFrame.Backed s.external.ram)
    (a v : Addr) (bounds : InFrame a) : SlotFacts s a v :=
  ⟨write_core hc a v bounds,write_backed back a v,write_descriptors s a v bounds,
   write_journal s a v,write_quiet s a v bounds,write_status s a v,write_word s a v⟩

end Kernel.Proofs.Direct.InterruptPush
