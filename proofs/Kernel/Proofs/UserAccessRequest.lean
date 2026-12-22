import Kernel.Proofs.UserAccessByte
import Kernel.Proofs.UserAccessStores

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.maxSteps 440

def Width (n : Nat) : Prop :=
  n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 ∨ n = 80 ∨ n = 112 ∨ n = 128 ∨ n = 224 ∨
    n = 256 ∨ n = 384 ∨ n = 512 ∨ n = 1024

variable {n : Nat} {s z : BusCpu} {i : Fin 16} {seg : Segment} {off a : Addr}

theorem Width.valid (w : Width n) :
    (((n : Int) == 8) || ((n : Int) == 16) || ((n : Int) == 32) || ((n : Int) == 64) ||
     ((n : Int) == 80) || ((n : Int) == 112) || ((n : Int) == 128) || ((n : Int) == 224) ||
     ((n : Int) == 256) || ((n : Int) == 384) || ((n : Int) == 512) || ((n : Int) == 1024)) = true := by
  rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem Width.bounds (w : Width n) : 0 < n/8 ∧ n/8 ≤ 4096 ∧ n % 8 = 0 := by
  unfold Width at w
  omega

noncomputable def logical (s : BusCpu) (seg : Segment) (off : Addr) (n : Nat) : Address_Translation :=
  { (logicalAddressFromOracle s.oracle seg s.CPL off).1 with num_bytes := (n / 8 : Nat) }

set_option backward.isDefEq.lazyWhnfCore false in
theorem create (s : BusCpu) (seg : Segment) (off : Addr) (w : Width n) :
    (Create_Logical_Address seg off n).run s = (.ok (logical s seg off n),afterFetches s 1) := by
  change _ = (_, {s with oracle := oracleSkip s.oracle 464})
  have wh := w.bounds
  have hp : decide ((n : Int) > 0) = true := decide_eq_true (by omega)
  rw [← logicalAddressFromOracle_oracle s.oracle seg s.CPL off]
  unfold Create_Logical_Address logical
  rw [stdPositiveRemainder_eq_pure (by omega : 0 ≤ (n : Int)) (by decide),
      stdPositiveDivide_eq_pure (by omega : 0 ≤ (n : Int)) (by decide),
      show (n : Int) % 8 = 0 by omega,
      show (n : Int) / 8 = (↑(n / 8 : Nat) : Int) by omega]
  simp only [hp,pure_bind,beq_self_eq_true,assert_of_true]
  rfl

def ac : Fault := .raised (.Exception_Info ⟨AC_Exception,0,0⟩)

def DataFault (e : Fault) : Prop :=
  ∃ info : Exception_Info, e = .raised (.Exception_Info info) ∧
    (info.vector = GP_Exception ∨ info.vector = SS_Exception ∨
     info.vector = PF_Exception ∨ info.vector = AC_Exception)

theorem gpFault : DataFault gp := ⟨⟨GP_Exception,0,0⟩,rfl,.inl rfl⟩
theorem ssFault : DataFault ss := ⟨⟨SS_Exception,0,0⟩,rfl,.inr (.inl rfl)⟩
theorem acFault : DataFault ac := ⟨⟨AC_Exception,0,0⟩,rfl,.inr (.inr (.inr rfl))⟩
theorem pfFault (v : Addr) (kind : Memory_Access_Type) (reason : Bool) :
    DataFault (pf v kind reason) :=
  ⟨⟨PF_Exception,v,code kind reason⟩,rfl,.inr (.inr (.inl rfl))⟩

theorem DataFault.hardware {e : Fault} (h : DataFault e) :
    ∃ info : Exception_Info, e = .raised (.Exception_Info info) ∧
      info.vector ∈ ([0,1,5,6,7,8,10,11,12,13,14,16,17,18,19,21] : List Int) ∧ info.vector ≠ 1 := by
  obtain ⟨info,he,v⟩ := h
  refine ⟨info,he,?_⟩
  rcases v with v|v|v|v <;> rw [v] <;> decide

theorem linearCases (l : Address_Translation) (a : Addr) (align : Memory_Alignment_Type) :
    (∃ e, DataFault e ∧ linearResult l a align = .error e) ∨
    linearResult l a align = .ok (linearize l a) := by
  unfold linearResult
  split
  · exact .inl ⟨gp,gpFault,rfl⟩
  split
  · exact .inr rfl
  split
  · exact .inl ⟨ss,ssFault,rfl⟩
  · exact .inl ⟨gp,gpFault,rfl⟩

def debugCheck (wr : Bool) (a : Addr) (count : Int) : Walk.Action Unit :=
  if wr then Check_Data_Write_Breakpoint a count else Check_Data_Read_Breakpoint a count

theorem debugCheck_run (wr : Bool) (a : Addr) (count : Int) (s : BusCpu) (hd : s.DR7 = 0x400) :
    (debugCheck wr a count).run s = (.ok (),s) := by
  cases wr
  · exact checkDataReadBreakpoint_run s a count ⟨hd⟩
  · exact checkDataWriteBreakpoint_run s a count ⟨hd⟩

theorem divide (n : Nat) (s : BusCpu) :
    (Std.Integer.Positive_Divide (n : Int) 8 : Walk.Action Int).run s = (.ok (↑(n/8 : Nat)),s) := by
  rw [stdPositiveDivide_eq_pure (by omega : 0 ≤ (n : Int)) (by decide),
      show (n : Int) / 8 = (↑(n/8 : Nat) : Int) by omega]
  rfl

variable [inst : Bindings] {α : Type}

noncomputable def request (seg : Segment) (off : Addr) (n : Nat) (align : Memory_Alignment_Type)
    (kind : Memory_Access_Type) (wr : Bool) (next : Address_Translation → Walk.Action α) :
    Walk.Action α := do
  let l ← Create_Logical_Address seg off n
  let ln ← Translate_Logical_To_Linear l align (← get).CS false
  debugCheck wr ln.linear_address (← Std.Integer.Positive_Divide n 8)
  let p ← Translate_Linear_To_Physical.interpreted ln kind
  next p

theorem variantHardware (h : UserState.Hardware inst i s) (v : UserInstr.Prefix.Variant i s z) :
    UserState.Hardware inst i z := by
  obtain ⟨_,_,_,ha,rfl⟩ := v
  exact h.transfer rfl (readFrame (s := s) ha)

omit inst in
theorem variantLogical (v : UserInstr.Prefix.Variant i s z) (seg : Segment) (off : Addr) (n : Nat) :
    logical z seg off n = logical s seg off n := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

set_option hygiene false in
local macro "address_setup" : tactic => `(tactic| (
  have hw := variantHardware h v
  have ht : Walk.Machine inst (afterFetches z 1) := hw.machine.transfer rfl
  have pos : 0 < (logical s seg off n).num_bytes := by
    change (0 : Int) < (↑(n/8 : Nat) : Int)
    have := w.bounds
    omega
  have lin := linear ht hw.flat (logical s seg off n) a hs pos align false
  rw [eq] at lin
  unfold request
  rw [specM_bind_run _ _ (create z seg off w), variantLogical v,
    specM_bind_run _ _ (show (get : Walk.Action BusCpu).run (afterFetches z 1) =
      (.ok (afterFetches z 1),afterFetches z 1) from rfl)]))

theorem prepare (h : UserState.Hardware inst i s) (holes : Holes s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i) (hs : SegmentOK seg off a)
    (w : Width n) (align : Memory_Alignment_Type) (kind : Memory_Access_Type)
    (wr : Bool) (next : Address_Translation → Walk.Action α) :
    (∃ e, DataFault e ∧ ∀ z, UserInstr.Prefix.Variant i s z →
      (request seg off n align kind wr next).run z = (.error e,afterFetches z 1)) ∨
    (∃ p, Span i p (n/8) ∧ p.translation1.memory_type = .Memory_Type_Write_Back ∧
      ∀ z, UserInstr.Prefix.Variant i s z →
        (request seg off n align kind wr next).run z = (next p).run (afterFetches z 1)) := by
  rcases linearCases (logical s seg off n) a align with ⟨e,fault,eq⟩ | eq
  · refine .inl ⟨e,fault,?_⟩
    intro z v
    address_setup
    exact specM_bind_run_error _ _ lin
  let l := linearize (logical s seg off n) a
  have hu : User l := by
    refine ⟨?_,rfl⟩
    unfold Is_User_Mode_Access
    rw [show l.translation_cpl = 3 from h.cpl]
    rfl
  have tabs : Tables s.external.ram i := ⟨h.focus.tree,h.focus.boot,h.focus.devices,holes,backed⟩
  have go (z : BusCpu) (v : UserInstr.Prefix.Variant i s z) :
      (request seg off n align kind wr next).run z =
        (Translate_Linear_To_Physical.interpreted l kind >>= next).run (afterFetches z 1) := by
    address_setup
    spec_bind_with lin
    spec_bind_with (divide n (afterFetches z 1))
    spec_bind_with (debugCheck_run wr a _ (afterFetches z 1) hw.debug)
    rfl
  rcases tabs.access (n := n/8) hu kind rfl w.bounds.1 w.bounds.2.1 h.cpl with
      ⟨addr,reason,fail⟩ | ⟨p,span,wb,run⟩
  · refine .inl ⟨_,pfFault addr kind reason,?_⟩
    intro z v
    rw [go z v]
    exact specM_bind_run_error _ _ (fail _ (variantAttempt h v 1))
  · refine .inr ⟨p,span,wb,?_⟩
    intro z v
    rw [go z v]
    exact specM_bind_run _ _ (run _ (variantAttempt h v 1))

end Kernel.Proofs.Direct.UserAccess
