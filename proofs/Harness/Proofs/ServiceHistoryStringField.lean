import Harness.Proofs.ServiceHistoryFieldLoop

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Field
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {stop pc : Nat} {p : Word} {allow : Bool} {r : Option Bytes} {ch : UInt8}

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem fieldEq : (field n allow xs).map Prod.snd =
    (eat xs [34]).bind (fun bs => tail n 0 allow bs) := by
  unfold field tail
  cases e : eat xs [34] with
  | none => rfl
  | some ys =>
    cases f : fieldTail n ys with
    | none => simp [f]
    | some result =>
      simp [f,guard]; split <;> rfl

variable [StackModel σ] [Separate σ]

theorem entered (h : Active code s t 0x2a8d) (input : Remaining t.external (gpr s 7) stop xs)
    (loc : gpr t 12 = gpr s 7) (cap : dword t 15 = word32 n)
    (flag : dword t 3 ≠ 0 ↔ allow = true) (zero : gpr t 14 = 0) (small : n+1 < 2^32) :
    Result s stop (tail n 0 allow xs) := by
  obtain ⟨p,v,bound⟩ := input
  have input : Remaining t.external (gpr s 7) stop xs := ⟨p,v,bound⟩
  obtain ⟨a,pa,ga⟩ := at2a8d h.toSite.start (by rw [loc]; exact h.saved.live.read (.inl v.count))
  obtain ⟨b,pb,gb,fb⟩ := at2a92 pa
  obtain ⟨c,pc,gc⟩ := at2a94 pb
  have len : dword a 0 = word32 xs.length := by rw [dword,ga,loc,v.len]; exact low32 _
  rw [fb,len] at pc
  by_cases nil : xs = []
  · subst xs
    rw [tail_nil]
    exact fail (h.move pc (by rw [gc,gb,ga]; rfl)) (by rw [gc,gb,ga]; exact zero)
  rw [Controller.UTF8.nonzero (List.length_pos_iff.mpr nil) v.small] at pc
  obtain ⟨d,pd,gd⟩ := at2a9a pc
  obtain ⟨u,pu,gu⟩ := at2a9d pd
  rw [BitVec.xor_self] at gd gu
  apply loop
  rw [Restart,ite_eq_right nil]
  refine ⟨u,⟨h.move pu (by rw [gu,gd,gc,gb,ga]; rfl),
    ⟨?_,?_,?_,?_,?_,by omega⟩,pu.mem.symm ▸ input⟩,?_⟩
  · rw [gu,gd,gc,gb,ga]; exact loc
  · rw [dword,gu,gd,gc,gb,ga,Nat.zero_add]; exact cap
  · rw [dword,gu,gd]; rfl
  · rw [dword,gu,gd,gc,gb,ga]; exact flag
  · rw [gu]; rfl
  · rw [dword,gu,gd,gc,gb]; exact len

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Field
