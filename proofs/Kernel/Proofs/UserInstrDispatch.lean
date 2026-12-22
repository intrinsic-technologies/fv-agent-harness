import Kernel.Proofs.UserInstrUnselected
import Kernel.Proofs.UserInstrFull

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {i : Fin 16} {s : BusCpu}

private theorem classify (m : Instruction_Map) :
    m = .Map_Invalid ∨ m = .Map_Legacy_0 ∨ m = .Map_Legacy_1 ∨ ∃ msg, gapMessage m = some msg := by
  cases m <;> first
    | exact .inl rfl
    | exact .inr (.inl rfl)
    | exact .inr (.inr (.inl rfl))
    | exact .inr (.inr (.inr ⟨_,rfl⟩))

variable [inst : Bindings]

def Runs (i : Fin 16) (s : BusCpu) (n : Nat) (a : Prefix.PM Unit) : Prop :=
  ∀ z, Prefix.Variant i s z → Fetch_And_Execute.run z = a.run (afterFetches z n)

inductive Dispatch (i : Fin 16) (s : BusCpu) : Prop
  | replay (done : FullReplay i s)
  | primary (ctx : Instruction_Context) (ip : Addr) (op : BitVec 8) (n : Nat)
      (legacy : Prefix.Legacy s ctx)
      (seen : (op == 15) = false → Prefix.Seen s ip op)
      (run : Runs i s n (completeDecoded (scanPreservesRepeat op ctx) (Decode_Legacy_0 ip ctx)))
  | escape (ctx : Instruction_Context) (ip : Addr) (n : Nat)
      (legacy : Prefix.Legacy s ctx)
      (run : Runs i s n (completeDecoded false (Decode_Legacy_1 ip ctx)))

theorem dispatch (ready : FullReady s) (mode : Prefix.Mode s)
    (env : Walk.PlatformControls inst) (xcr : s.XCR0 = 1) (mem : Prefix.Bytes i s) :
    Dispatch i s := by
  obtain ⟨r,n,post,run⟩ := Prefix.maps mode env xcr mem
  have scan (z : BusCpu) (v : Prefix.Variant i s z) :
      (Decode_Prefixes z.RIP).run z = some (r,afterFetches z n) := by
    rw [v.rip]
    have h := run z v
    rw [afterFetches_zero] at h
    exact h
  cases r with
  | error e =>
    apply Dispatch.replay
    change Prefix.Fault e ∨ e = Prefix.ud at post
    rcases post with ⟨info,rfl,ve⟩ | rfl
    · refine .fault ready n info ?_ fun z v => fetch_prefix_error (scan z v)
      exact ve.imp_right Or.inl
    · exact .fault ready n ⟨UD_Exception,0,0⟩ (.inr (.inr rfl))
        fun z v => fetch_prefix_error (scan z v)
  | ok value =>
    obtain ⟨c,m,ip,op⟩ := value
    change (Prefix.Legacy s c ∧ ((op == 15) = false → Prefix.Seen s ip op)) ∨
      (m ≠ .Map_Legacy_0 ∧ m ≠ .Map_Legacy_1) at post
    rcases classify m with rfl | rfl | rfl | ⟨msg,tag⟩
    · exact .replay (.fault ready n ⟨UD_Exception,0,0⟩ (.inr (.inr rfl))
        fun z v => fetch_invalid (scan z v))
    · obtain ⟨h,seen⟩ := post.resolve_right (fun bad => bad.1 rfl)
      refine .primary c ip op n h seen ?_
      intro z v
      rw [fetch_legacy0 (scan z v),h.1.1.2.1,Bool.false_or]
    · have h := (post.resolve_right (fun bad => bad.2 rfl)).1
      refine .escape c ip n h ?_
      intro z v
      rw [fetch_legacy1 (scan z v),h.1.1.2.1]
    · obtain ⟨e,l,stop,run⟩ := Prefix.unselected (n := n) env mode mem tag ip c
      have fetch (z : BusCpu) (v : Prefix.Variant i s z) :=
        fetch_unselected tag (scan z v) (run z v)
      rcases stop with ⟨info,rfl,ve⟩ | rfl | rfl
      · exact .replay (.fault ready l info (ve.imp_right Or.inl) fetch)
      · exact .replay (.fault ready l ⟨UD_Exception,0,0⟩ (.inr (.inr rfl)) fetch)
      · exact .replay (.gap (gapMessage.tag tag) l fetch)

end Kernel.Proofs.Direct.UserInstr
