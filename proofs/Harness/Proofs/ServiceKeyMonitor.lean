import Harness.Proofs.ServiceStepsWindow
import Harness.Proofs.ServiceHistoryMemory
import Harness.Proofs.ServiceDecodeMemory

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Monitor
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open X86.Machine.Bindings.PhysicalAccess
open Harness.Proofs.KernelSupport.LifterPaging
open Slot (Mem CPU home pages)

def Public (x : Word) (n : Nat) : Prop :=
  x.toNat + n ≤ 2^64 ∧
  (x.toNat + n ≤ 0x103ef0000 ∨ 0x103ef1000 ≤ x.toNat) ∧
  (x.toNat + n ≤ 0x100de79a4 ∨ 0x100de7db0 ≤ x.toNat)

instance (x : Word) (n : Nat) : Decidable (Public x n) := by
  unfold Public; infer_instance

def allow (ty : Memory_Access_Type) (x : Word) (n : Nat) : Bool :=
  match ty with
  | .Memory_Execute | .Memory_Write => true
  | _ => decide (Public x n)

theorem history {x : Word} {n : Nat} (ok : History.Machine.Readable x n) : Public x n := by
  unfold History.Machine.Readable History.Machine.Writable at ok
  unfold Public; omega

def normal (l : Address_Translation) (mode : Memory_Access_Type) :=
  (Translate_Linear_To_Physical.interpreted (σ := Mem) l mode)

scoped instance (priority := high) translation : Translate_Linear_To_Physical.Semantics Mem where
  call l mode := if allow mode l.linear_address l.num_bytes.toNat then normal l mode
    else fun s => (.error (.executionEnded false),s)

theorem permitted (l : Address_Translation) (mode : Memory_Access_Type)
    (yes : allow mode l.linear_address l.num_bytes.toNat = true) :
    Translate_Linear_To_Physical.interpreted (σ := Mem) l mode = normal l mode := by
  change (if allow mode l.linear_address l.num_bytes.toNat then normal l mode
    else fun s => (.error (.executionEnded false),s)) = _
  rw [ite_eq_left yes]

theorem denied (l : Address_Translation) (mode : Memory_Access_Type) (s : CPU)
    (read : mode = .Memory_Read ∨ mode = .Memory_Read_Modify_Write)
    (i : Nat) (inside : l.linear_address.toNat ≤ i ∧ i < l.linear_address.toNat + l.num_bytes.toNat)
    (secret : History.Machine.Sensitive i) :
    (Translate_Linear_To_Physical.interpreted l mode).run s = (.error (.executionEnded false),s) := by
  have bad : ¬ Public l.linear_address l.num_bytes.toNat := by
    unfold History.Machine.Sensitive at secret; unfold Public; omega
  have no : allow mode l.linear_address l.num_bytes.toNat = false := by
    rcases read with rfl|rfl <;> exact decide_eq_false bad
  change (if allow mode l.linear_address l.num_bytes.toNat then normal l mode
    else fun s => (.error (.executionEnded false),s)) s = _
  rw [no]; rfl

scoped instance (priority := high) fetch : MemoryModel Mem where
  toMemoryLayout := Virtual.layout home pages
  ModelReady := Virtual.Ok
  FetchReady := Virtual.Ok
  modelReady_of_fixedPart h f eq := h.other f eq
  modelReady_fetchReady h := h.other rfl rfl
  fetchReady_afterFetches h _ := h.other rfl rfl
  fetchReady_cs h := h.window.ctl.cpu.cs
  fetchReady_lma h := h.window.ctl.cpu.efer.lma
  fetchReady_cr0 h := h.window.ctl.cr0.toProtectedModePaging
  fetchSegment _ := ⟨_,rfl⟩
  fetchByte s k ip byte h top hb seg hs := by
    have eq : seg = nullDataSegment s.CS := (Except.ok.inj hs).symm
    subst seg
    obtain ⟨log,lin,ph,first,second,tr,last⟩ := h.fetch k top hb
    refine ⟨log,lin,ph,first,second,?_,last⟩
    rw [permitted _ _ rfl]
    exact tr

scoped instance (priority := high) dataModel : DataModel Mem where
  DataReady := Virtual.Ok
  Accessible mode m x n := Virtual.Usable m x n ∧ allow mode x n = true
  dataReady_cs h := h.window.ctl.cpu.cs
  dataReady_lma h := h.window.ctl.cpu.efer.lma
  dataReady_debug h := h.window.ctl.cpu.debug
  dataReady_cpl {s} h := by
    have eq : s.CPL = 3 := h.window.ctl.user
    rw [eq]; decide
  dataReady_smrr h := h.window.ctl.smrr
  dataReady_oracle h _ := h.other rfl rfl
  modelReady_dataReady h := h
  dataReady_of_fixedPart h f eq := h.other f eq
  modelReady_segments h := h.segments
  StoreSafe v := Window.Span pages v.toNat
  modelReady_memStore _ _ x h _ safe f m := h.store f x m safe
  alignmentOff h := h.align_ok
  canonical h := h.canonical
  lass h := h.lass_ok
  accessible_present h := h.1.2
  accessible_write {_ m _ _} x b h :=
    ⟨⟨h.1.1,fun i hi => MemoryLayout.write_present m x _ b (h.1.2 i hi)⟩,h.2⟩
  read_write_self m v _ x h _ i hi := by
    apply Virtual.read_written
    exact (Window.translates.mp (Window.reaches_byte home h.1.1 hi)).1
  read_write_offset m x y b diff := Virtual.read_other m x y b (fun eq => diff (eq ▸ rfl))
  translate h l mode n size pos bound shadow explicit cpl _ ok := by
    obtain ⟨ph,_,tr,id,_⟩ := Virtual.translate h.window l mode n size pos bound shadow
      (cpl.trans h.window.ctl.user) explicit ok.1.1
    refine ⟨_,?_,id⟩
    rw [permitted _ _ (by rw [size,Int.toNat_natCast]; exact ok.2)]
    exact tr

scoped instance (priority := high) stackModel : StackModel Mem where
  modelReady_stack h := h.stack
  dataReady_cet h := h.window.ctl.cr4.toControlFlowEnforcementDisabled
  translateStack h l n size pos bound shadow explicit cpl _ ok := by
    obtain ⟨ph,_,tr,id,_⟩ := Virtual.translate h.window l .Memory_Write n size pos bound shadow
      (cpl.trans h.rpl) explicit ok.1.1
    refine ⟨_,?_,id⟩
    rw [permitted _ _ rfl]
    exact tr

end JobChannel.HTTPS.Agent.ServiceElf.Monitor
