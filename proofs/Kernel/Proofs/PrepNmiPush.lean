import Kernel.Proofs.PrepNmiStack

namespace Kernel.Proofs.Direct.PrepNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def write (s : Cpu) (a v : Addr) : Cpu :=
  { stackAccess s with external := memStore s.external a v }

theorem write_ss (s : Cpu) (a v : Addr) : (write s a v).SS = s.SS := rfl

theorem write_fixed (s : Cpu) (a v : Addr) : fixedPart (write s a v) = fixedPart s := rfl
theorem write_external (s : Cpu) (a v : Addr) :
    (write s a v).external = memStore s.external a v := rfl
theorem write_oracle (s : Cpu) (a v : Addr) :
    (write s a v).oracle = oracleSkip s.oracle 336 := rfl

abbrev afterSS (early : Bool) (b : X86.State Ram) (s : Cpu) :=
  write s (slot early 32) (BitVec.zeroExtend 64 b.SS.selector)

abbrev afterRsp (early : Bool) (b : X86.State Ram) (s : Cpu) :=
  write (afterSS early b s) (slot early 24) (regRsp b)

abbrev afterFlags (early : Bool) (b : X86.State Ram) (s : Cpu) :=
  write (afterRsp early b s) (slot early 16) (expectedNmiSavedRflags b)

abbrev afterCS (early : Bool) (b : X86.State Ram) (s : Cpu) :=
  write (afterFlags early b s) (slot early 8) (BitVec.zeroExtend 64 b.CS.selector)

def five (early : Bool) (b : X86.State Ram) (s : Cpu) : Cpu :=
  write (afterCS early b s) (slot early 0) b.RIP

theorem five_external (early : Bool) (b : X86.State Ram) (s : Cpu) :
    (five early b s).external = pushed early b s.external := by
  simp only [five,afterCS,afterFlags,afterRsp,afterSS,write_external,pushed]

theorem five_trace (early : Bool) (b : X86.State Ram) (s : Cpu) :
    (five early b s).traceEventsRev = List.replicate 5 ("isa.memory","store") ++ s.traceEventsRev := rfl

theorem five_oracle (early : Bool) (b : X86.State Ram) (s : Cpu) :
    (five early b s).oracle = oracleSkip s.oracle 1680 := by
  simp only [five,afterCS,afterFlags,afterRsp,afterSS,write_oracle,oracleSkip_oracleSkip]

private def update (s t : Cpu) : Cpu :=
  { s with external := t.external, oracle := t.oracle, traceEventsRev := t.traceEventsRev }

private theorem update_write (s t : Cpu) (a v : Addr) :
    update (write s a v) t = update s t := rfl

private theorem only_write (s : Cpu) (a v : Addr) :
    write s a v = update s (write s a v) := rfl

theorem five_eq (early : Bool) (b : X86.State Ram) (s : Cpu) :
    five early b s = { s with
      external := pushed early b s.external
      oracle := oracleSkip s.oracle 1680
      traceEventsRev := List.replicate 5 ("isa.memory","store") ++ s.traceEventsRev } := by
  have h : five early b s = update s (five early b s) := by
    calc
      five early b s = update (afterCS early b s) (five early b s) := only_write _ (slot early 0) b.RIP
      _ = _ := by simp only [afterCS,afterFlags,afterRsp,afterSS,update_write]
  unfold update at h
  rw [five_external,five_oracle,five_trace] at h
  exact h

theorem five_fixed (early : Bool) (b : X86.State Ram) (s : Cpu) :
    fixedPart (five early b s) = fixedPart s := by
  simp only [five,afterCS,afterFlags,afterRsp,afterSS,write_fixed]

variable [inst : Bindings]

structure FiveSpec (early : Bool) (b : X86.State Ram) (s : Cpu) : Prop where
  ss : (Push_Stack s.SS (slot early 40) kcs 64 64 (BitVec.zeroExtend 64 b.SS.selector) false).run s =
    (.ok ((slot early 32) : Addr),afterSS early b s)
  rsp : (Push_Stack s.SS (slot early 32) kcs 64 64 (regRsp b) false).run (afterSS early b s) =
    (.ok ((slot early 24) : Addr),afterRsp early b s)
  flags : (Push_Stack s.SS (slot early 24) kcs 64 64 (expectedNmiSavedRflags b) false).run
    (afterRsp early b s) = (.ok ((slot early 16) : Addr),afterFlags early b s)
  cs : (Push_Stack s.SS (slot early 16) kcs 64 64 (BitVec.zeroExtend 64 b.CS.selector) false).run
    (afterFlags early b s) = (.ok ((slot early 8) : Addr),afterCS early b s)
  rip : (Push_Stack s.SS (slot early 8) kcs 64 64 b.RIP false).run (afterCS early b s) =
    (.ok ((slot early 0) : Addr),five early b s)

variable [mm : MemoryModel Ram] [dm : DataModel Ram] [sm : StackModel Ram]
variable {early : Bool} {s : Cpu}

omit sm in
theorem StackReady.store (h : StackReady early s) (hb : Backed early s.external)
    (i : Nat) (v : Addr) (hi : i ≤ 32) :
    StackReady early (write s (slot early i) v) ∧
    Backed early (write s (slot early i) v).external := by
  have r := h.writable hi (t := s) hb
  have m : MemoryModel.ModelReady (write s (slot early i) v) :=
    DataModel.modelReady_memStore (slot early i) v h.model r.low r.safe rfl rfl
  exact ⟨⟨m,h.cs,h.stack,h.env,h.readable,h.writable⟩,hb.store _ _⟩

theorem StackReady.push (h : StackReady early s) (hb : Backed early s.external)
    (i : Nat) (v : Addr) (hi : i ≤ 32) {ss : Segment} (hs : s.SS = ss) :
    (Push_Stack ss (slot early (i+8)) kcs 64 64 v false).run s =
      (.ok (slot early i),write s (slot early i) v) := by
  have diff : slot early (i+8) - 8 = slot early i := by
    unfold slot
    rw [← Nat.add_assoc,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have hw := h.writable hi (t := s) hb
  rw [← diff] at hw
  have push := pushStack_run_data s h.data h.stack _ v hw false
  rw [h.cs,diff,hs] at push
  exact push

theorem five_spec (hc : StackReady early s) (back : Backed early s.external)
    (b : Cpu) : FiveSpec early b s := by
  have ss := hc.store back 32 (BitVec.zeroExtend 64 b.SS.selector) (by decide)
  have sp := ss.1.store ss.2 24 (regRsp b) (by decide)
  have fl := sp.1.store sp.2 16 (expectedNmiSavedRflags b) (by decide)
  have cs := fl.1.store fl.2 8 (BitVec.zeroExtend 64 b.CS.selector) (by decide)
  have ss₁ : (afterSS early b s).SS = s.SS := write_ss _ _ _
  have ss₂ : (afterRsp early b s).SS = s.SS := (write_ss _ _ _).trans ss₁
  have ss₃ : (afterFlags early b s).SS = s.SS := (write_ss _ _ _).trans ss₂
  have ss₄ : (afterCS early b s).SS = s.SS := (write_ss _ _ _).trans ss₃
  exact ⟨hc.push back 32 _ (by decide) rfl,
    ss.1.push ss.2 24 _ (by decide) ss₁,
    sp.1.push sp.2 16 _ (by decide) ss₂,
    fl.1.push fl.2 8 _ (by decide) ss₃,
    cs.1.push cs.2 0 _ (by decide) ss₄⟩

end Kernel.Proofs.Direct.PrepNmi
