import Kernel.Proofs.PrepCert
import Kernel.Proofs.PrepQuietCaller
import Kernel.Proofs.PrepQuietSites

namespace Kernel.Proofs.Direct.PrepQuiet.Clear

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 650000

variable {w : InitialWorld} {l : Loader} {x y : View} {s ret dst p : Addr} {n i : Nat}

theorem enter (h : Caller w l s ret dst p n x) :
    PrepCert.Cert w l 5 x (fun y => ∃ a, y = prologue x a) := by
  have off : x.sp-8 = s := by
    change x.regs[4]-8 = s
    rw [h.sp,BitVec.add_sub_cancel]
  have safe : PrepCert.Store x.ram (x.sp-8) 8 := off.symm ▸ h.push
  have permit : PrepCert.Permit w l (.store (x.sp-8) x.regs[5]) := off.symm ▸ h.push_permit
  have code : PrepCert.Cert w l 5 ⟨0x206ef0,x.regs,x.flags,x.ram⟩
      (fun y => ∃ a, y = prologue x a) := by
    refine .issue ip206ef0 rfl safe fun _ => ⟨?_,permit,?_⟩
    · change inText 0x206ef1
      unfold inText
      decide
    refine .issue ip206ef1 rfl trivial fun _ => ⟨?_,trivial,?_⟩
    · change inText 0x206ef4
      unfold inText
      decide
    refine .issue ip206ef4 rfl trivial fun _ => ⟨?_,trivial,?_⟩
    · change inText 0x206ef7
      unfold inText
      decide
    refine .issue ip206ef7 rfl trivial fun a => ⟨?_,trivial,?_⟩
    · change inText 0x206efa
      unfold inText
      decide
    refine .issue ip206efa rfl ?_ fun _ => ⟨?_,trivial,.done ⟨a,rfl⟩⟩
    · intro _
      change (0x206f0c#64).toNat < 2^30
      decide
    · change inText (prologue x a).pc
      rw [prologue_pc h.len (by have := h.bounds; omega)]
      split <;> unfold inText <;> decide
  rw [← h.pc] at code
  exact code

theorem align (h : Caller w l s ret dst p n x) (a : Sample) :
    PrepCert.Cert w l (Fill.setup n) (prologue x a) (Loop x s dst p n 0) := by
  by_cases ne : n = 0
  · subst n
    exact .done (Loop.empty h.sp h.arg h.len a)
  have bound : n < 2^64 := by have := h.bounds; omega
  have pc : (prologue x a).pc = 0x206efc :=
    (prologue_pc h.len bound a).trans (ite_eq_right ne)
  have next : (prologue x a).pc+2 = 0x206efe := by rw [pc] <;> decide
  rw [Fill.setup,ite_eq_right ne]
  refine .issue ip206efc pc trivial fun b => ⟨?_,trivial,?_⟩
  · change inText ((prologue x a).pc+2)
    rw [next]
    unfold inText
    decide
  refine .issue ip206efe next trivial fun _ =>
    ⟨?_,trivial,.done (Loop.start h.sp h.arg h.len ne bound a b)⟩
  change inText ((prologue x a).pc+2+2)
  rw [next]
  unfold inText
  decide

theorem entry (h : Caller w l s ret dst p n x) :
    PrepCert.Cert w l (5+Fill.setup n) x (Loop x s dst p n 0) := by
  apply (enter h).bind
  rintro _ ⟨a,rfl⟩
  exact align h a

private theorem comparison (z : View) (a b : Sample) :
    execute (Form.cmp64 0x48 0xca) b z = execute (Form.cmp64 0x48 0xca) a z := rfl

theorem after_byte (loop : Loop x s dst p n i y) (hi : i < n)
    (bound : p.toNat+n ≤ 2^38) :
    PrepCert.Cert w l 3 (stored x y p i) (Loop x s dst p n (i+1)) := by
  refine .issue ip206f04 rfl trivial fun a => ⟨?_,trivial,?_⟩
  · change inText 0x206f07
    unfold inText
    decide
  refine .issue ip206f07 rfl trivial fun b => ⟨?_,trivial,?_⟩
  · change inText 0x206f0a
    unfold inText
    decide
  let z := execute (Form.inc64 0x48 0xc1) a (stored x y p i)
  change PrepCert.Cert w l 1 (execute (Form.cmp64 0x48 0xca) b z) (Loop x s dst p n (i+1))
  rw [comparison z a b]
  exact PrepCert.Cert.jcc ip206f0a 0x206f00 0x206f0c (by decide +kernel) (by decide)
    (by unfold inText; decide) (by unfold inText; decide) rfl (.done (loop.progress hi bound a))

theorem restore (h : Caller w l s ret dst p n x) (loop : Loop x s dst p n n y) :
    PrepCert.Cert w l 2 y (Post s ret dst p n x) := by
  have pc : y.pc = 0x206f0c := loop.pc.trans (by simp [Fill.next])
  have next : y.pc+1 = 0x206f0d := by rw [pc] <;> decide
  obtain ⟨first,second⟩ := loop.stack_reads h
  have rsp : y.sp = s := loop.sp
  have available : PrepCert.Read y.ram y.sp 8 := rsp.symm ▸ first
  refine .issue ip206f0c pc available fun a => ⟨?_,trivial,?_⟩
  · change inText (y.pc+1)
    rw [next]
    unfold inText
    decide
  have top : (popped y a).sp = s+8 := by
    direct_regs [popped,execute,Form.pop,shortReg,loop.sp]
  have rd : memLoad (popped y a).ram (popped y a).sp 64 = ret := by
    rw [top]
    exact (loop.mem.saved h.stack_area h.fetch).2
  have safe : PrepCert.Read (popped y a).ram (popped y a).sp 8 := by
    rw [top]
    exact second
  refine .issue ip206f0d next ⟨safe,?_⟩ fun _ =>
    ⟨?_,trivial,.done (loop.restore h.stack_area h.fetch a)⟩
  · change (memLoad (popped y a).ram (popped y a).sp 64).toNat < 2^30
    rw [rd]
    exact Nat.lt_trans h.target.2 (by decide)
  · change inText (memLoad (popped y a).ram (popped y a).sp 64)
    rw [rd]
    exact h.target

end Kernel.Proofs.Direct.PrepQuiet.Clear
