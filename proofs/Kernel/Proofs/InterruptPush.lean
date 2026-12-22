import Kernel.Proofs.InterruptPushSlot

namespace Kernel.Proofs.Direct.InterruptPush
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {s : BusCpu}

abbrev afterSS (b : X86.State Ram) (s : BusCpu) :=
  write s 0x1208ff8 (BitVec.zeroExtend 64 b.SS.selector)

abbrev afterRsp (b : X86.State Ram) (s : BusCpu) :=
  write (afterSS b s) 0x1208ff0 (regRsp b)

abbrev afterFlags (b : X86.State Ram) (s : BusCpu) :=
  write (afterRsp b s) 0x1208fe8 (expectedNmiSavedRflags b)

abbrev afterCS (b : X86.State Ram) (s : BusCpu) :=
  write (afterFlags b s) 0x1208fe0 (BitVec.zeroExtend 64 b.CS.selector)

def five (b : X86.State Ram) (s : BusCpu) : BusCpu :=
  write (afterCS b s) 0x1208fd8 b.RIP

theorem five_external (b : X86.State Ram) (s : BusCpu) :
    (five b s).external = InterruptFrame.pushed b s.external := by
  simp only [five,afterCS,afterFlags,afterRsp,afterSS,write_external,InterruptFrame.pushed]

theorem five_trace (b : X86.State Ram) (s : BusCpu) :
    (five b s).traceEventsRev = List.replicate 5 ("isa.memory","store") ++ s.traceEventsRev := rfl

theorem five_oracle (b : X86.State Ram) (s : BusCpu) :
    (five b s).oracle = oracleSkip s.oracle 1680 := by
  simp only [five,afterCS,afterFlags,afterRsp,afterSS,write_oracle,oracleSkip_oracleSkip]

private def update (s t : BusCpu) : BusCpu :=
  { s with external := t.external, oracle := t.oracle, traceEventsRev := t.traceEventsRev }

private theorem update_write (s t : BusCpu) (a v : Addr) :
    update (write s a v) t = update s t := rfl

private theorem only_write (s : BusCpu) (a v : Addr) :
    write s a v = update s (write s a v) := rfl

theorem five_eq (b : X86.State Ram) (s : BusCpu) :
    five b s = { s with
      external := InterruptFrame.pushed b s.external
      oracle := oracleSkip s.oracle 1680
      traceEventsRev := List.replicate 5 ("isa.memory","store") ++ s.traceEventsRev } := by
  have h : five b s = update s (five b s) := by
    calc
      five b s = update (afterCS b s) (five b s) := only_write _ 0x1208fd8 b.RIP
      _ = _ := by simp only [afterCS,afterFlags,afterRsp,afterSS,update_write]
  unfold update at h
  rw [five_external,five_oracle,five_trace] at h
  exact h

theorem five_fixed (b : X86.State Ram) (s : BusCpu) :
    fixedPart (five b s) = fixedPart s := by
  simp only [five,afterCS,afterFlags,afterRsp,afterSS,write_fixed]

theorem five_pages (b : X86.State Ram) (s : BusCpu) :
    Frame BootPT.area s.external.ram (five b s).external.ram := by
  rw [five_external]
  exact InterruptFrame.page_frame b s.external

variable [inst : Bindings]

theorem five_core (hc : EntryCore inst s) (b : X86.State Ram) :
    EntryCore inst (five b s) :=
  hc.transfer (five_fixed b s) (five_pages b s)

structure FiveSpec (b : X86.State Ram) (s : BusCpu) : Prop where
  ss : (Push_Stack s.SS 0x1209000 kcs 64 64 (BitVec.zeroExtend 64 b.SS.selector) false).run s =
    (.ok (0x1208ff8 : Addr),afterSS b s)
  rsp : (Push_Stack s.SS 0x1208ff8 kcs 64 64 (regRsp b) false).run (afterSS b s) =
    (.ok (0x1208ff0 : Addr),afterRsp b s)
  flags : (Push_Stack s.SS 0x1208ff0 kcs 64 64 (expectedNmiSavedRflags b) false).run
    (afterRsp b s) = (.ok (0x1208fe8 : Addr),afterFlags b s)
  cs : (Push_Stack s.SS 0x1208fe8 kcs 64 64 (BitVec.zeroExtend 64 b.CS.selector) false).run
    (afterFlags b s) = (.ok (0x1208fe0 : Addr),afterCS b s)
  rip : (Push_Stack s.SS 0x1208fe0 kcs 64 64 b.RIP false).run (afterCS b s) =
    (.ok (0x1208fd8 : Addr),five b s)
  postSS : SlotFacts s 0x1208ff8 (BitVec.zeroExtend 64 b.SS.selector)
  postRsp : SlotFacts (afterSS b s) 0x1208ff0 (regRsp b)
  postFlags : SlotFacts (afterRsp b s) 0x1208fe8 (expectedNmiSavedRflags b)
  postCS : SlotFacts (afterFlags b s) 0x1208fe0 (BitVec.zeroExtend 64 b.CS.selector)
  postRip : SlotFacts (afterCS b s) 0x1208fd8 b.RIP

theorem five_spec (hc : EntryCore inst s) (back : InterruptFrame.Backed s.external.ram)
    (b : X86.State Ram) : FiveSpec b s := by
  have ss := write_spec hc back 0x1208ff8 (BitVec.zeroExtend 64 b.SS.selector) (by decide)
  have sp := write_spec ss.core ss.backed 0x1208ff0 (regRsp b) (by decide)
  have fl := write_spec sp.core sp.backed 0x1208fe8 (expectedNmiSavedRflags b) (by decide)
  have cs := write_spec fl.core fl.backed 0x1208fe0 (BitVec.zeroExtend 64 b.CS.selector) (by decide)
  have ip := write_spec cs.core cs.backed 0x1208fd8 b.RIP (by decide)
  have ss₁ : (afterSS b s).SS = s.SS := write_ss _ _ _
  have ss₂ : (afterRsp b s).SS = s.SS := (write_ss _ _ _).trans ss₁
  have ss₃ : (afterFlags b s).SS = s.SS := (write_ss _ _ _).trans ss₂
  have ss₄ : (afterCS b s).SS = s.SS := (write_ss _ _ _).trans ss₃
  exact ⟨slot_eq hc back 0x1209000 0x1208ff8 _ (by decide) (by decide) rfl,
    slot_eq ss.core ss.backed 0x1208ff8 0x1208ff0 _ (by decide) (by decide) ss₁,
    slot_eq sp.core sp.backed 0x1208ff0 0x1208fe8 _ (by decide) (by decide) ss₂,
    slot_eq fl.core fl.backed 0x1208fe8 0x1208fe0 _ (by decide) (by decide) ss₃,
    slot_eq cs.core cs.backed 0x1208fe0 0x1208fd8 _ (by decide) (by decide) ss₄,
    ss,sp,fl,cs,ip⟩

end Kernel.Proofs.Direct.InterruptPush
