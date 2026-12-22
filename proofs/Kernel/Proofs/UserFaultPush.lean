import Kernel.Proofs.UserFaultFrame
import Kernel.Proofs.RunNmiPush
import Kernel.Proofs.RunNmiDescriptors
import Kernel.Proofs.UserFaultTables
import Kernel.Proofs.UserRunBacking

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees DescriptorRead InterruptPush
open RunNmi (Access)
open UserRun (TrapBacked)
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option pp.structureInstances false

variable [inst : Bindings] {s : BusCpu}

theorem rsp0 (hc : Access inst s) (h : Tables s) :
    (Logical_Mem_Read s.TR 4 64 .Memory_Read .Normal_Alignment false).run s =
      (.ok (0x1240000 : Addr),dataAccess s "load") := by
  rw [h.tr]
  exact RunNmi.tr_word hc 4 rfl h.installed.rsp0 (by decide)

theorem ist1 (hc : Access inst s) (h : Tables s) (more : Installed s.external.ram) :
    (Logical_Mem_Read s.TR 0x24 64 .Memory_Read .Normal_Alignment false).run s =
      (.ok (0x1220000 : Addr),dataAccess s "load") := by
  rw [h.tr]
  exact RunNmi.tr_word hc 0x24 rfl more.ist1 (by decide)

namespace Payload

def value (d : Payload) : Nat → Addr
  | 0 => d.ss
  | 1 => d.rsp
  | 2 => d.flags
  | 3 => d.cs
  | 4 => d.rip
  | _ => d.error.getD 0

def pushed (d : Payload) (s : BusCpu) : Nat → BusCpu
  | 0 => s
  | k+1 => write (d.pushed s k) (d.pos (k+1)) (d.value k)

def count (d : Payload) : Nat := if d.error.isSome then 6 else 5

omit inst in
theorem external (d : Payload) (s : BusCpu) :
    (d.pushed s d.count).external = d.stores s.external := by
  unfold stores words count
  cases he : d.error <;>
    simp only [Option.isSome,Bool.false_eq_true,↓reduceIte,
      List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil,pushed,write_external,
      value,he,Option.getD]

omit inst in
theorem trace (d : Payload) (s : BusCpu) (k : Nat) :
    (d.pushed s k).traceEventsRev =
      List.replicate k ("isa.memory","store") ++ s.traceEventsRev := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pushed,write_trace,ih,List.replicate_succ,List.cons_append]

omit inst in
theorem oracle (d : Payload) (s : BusCpu) (k : Nat) :
    (d.pushed s k).oracle = oracleSkip s.oracle (336*k) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,pushed,oracleSkip,Nat.add_zero]
  | succ k ih =>
    rw [pushed,write_oracle,ih,oracleSkip_oracleSkip,Nat.mul_succ]

omit inst in
theorem eq (d : Payload) (s : BusCpu) :
    d.pushed s d.count = {s with
      external := d.stores s.external
      oracle := oracleSkip s.oracle (336*d.count)
      traceEventsRev := List.replicate d.count ("isa.memory","store") ++ s.traceEventsRev} := by
  rw [← d.external,← d.trace,← d.oracle]
  generalize d.count = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pushed]
    conv => lhs; rw [ih]
    rfl

omit inst in
theorem off_tables {p : Addr} (hp : BootPT.area p) : ¬ TrapFrameBytes Kernel.Spec.Layout.c6iMetalLayout p := by
  unfold BootPT.area at hp
  change ¬ ((0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
    (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000))
  omega

theorem ready (d : Payload) (hc : Access inst s) (hb : TrapBacked s.external.ram)
    (k : Nat) (hk : k ≤ 6) :
    Access inst (d.pushed s k) ∧ TrapBacked (d.pushed s k).external.ram := by
  induction k with
  | zero => exact ⟨hc,hb⟩
  | succ k ih =>
    obtain ⟨access,back⟩ := ih (by omega)
    have bounds := d.inside k hk
    rw [pushed]
    exact ⟨access.transfer (write_fixed _ _ _)
      (bus_store_frame _ _ _ (bounds.apart (fun _ h => off_tables h))),
      back.store (u := (d.pushed s k).external) _ _⟩

theorem push (d : Payload) (hc : Access inst s) (hb : TrapBacked s.external.ram)
    {ss : Segment} (stack : ss.is_stack = some true) (k : Nat) (hk : k < 6) :
    (Push_Stack ss (d.pos k) kcs 64 64 (d.value k) false).run (d.pushed s k) =
      (.ok (d.pos (k+1)),d.pushed s (k+1)) := by
  obtain ⟨access,back⟩ := d.ready hc hb k (by omega)
  have h := d.inside k hk
  exact RunNmi.pushAt access stack _ _ ⟨h.2.1,h.1⟩ (fun j hj => back _ (h.byte j hj))

end Payload
end Kernel.Proofs.Direct.UserFault
