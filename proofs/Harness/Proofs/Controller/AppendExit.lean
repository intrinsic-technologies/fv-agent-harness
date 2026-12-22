import Harness.Proofs.Controller.Buffer
import Harness.Proofs.Controller.AppendStack

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] [StackModel σ]

structure Appended (s t : X86.State σ) (d raw : Bytes) (n : Nat) : Prop where
  path : LocalPath appendCode s t
  checked : Compiled.incoming t.RIP = 0 → Compiled.Route appendCode s t
  ready : ReadyToStep t
  rip : t.RIP = stackTop s
  sp : stackPtr t = stackPtr s + 8
  saved : ∀ j ∈ preserved, gpr t j = gpr s j
  delta : Binary.Change s t usedAddr.toNat (stackPtr s).toNat
  untouched : ∀ x : Word, bufferEnd ≤ x.toNat → x.toNat < (pushAddr s).toNat →
    PhysicalMemory.read t.external x = PhysicalMemory.read s.external x
  reject : maxRequest < d.length+n → t.external = memStore s.external (pushAddr s) (gpr s 5)
  value : Assembled t d raw n

omit [StackModel σ] in
theorem Appended.buffer (run : Appended s t d raw raw.length)
    (input : Buffer s d) : Buffer t (after d raw raw.length) :=
  input.update run.delta run.value

omit [StackModel σ] [DataModel σ] in
theorem saved (h : Compiled.Pushed s a 0x461 (gpr s 5)) (m : Steady a b)
    (pop : Compiled.Restored b u 5 (gpr s 5)) (r : Compiled.Retired u t) :
    ∀ j ∈ preserved, gpr t j = gpr s j := by
  intro j ok
  have all : j ≠ 4 ∧ (j = 5 ∨ j ∉ ([0,1,2,5,8,9,10] : List Reg)) := by
    simp [preserved] at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have ne : j ∉ ([4] : List Reg) := fun hit => all.1 (List.mem_singleton.mp hit)
  rw [r.keep j ne]
  rcases all.2 with fp | outside
  · subst j; exact pop.set
  · have skip : j ∉ ([4,5] : List Reg) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨all.1,fun eq => outside (by rw [eq]; decide)⟩
    exact (pop.keep j skip).trans ((m j outside).trans (h.keep j ne))

theorem epilogue (file : appendCode.found img)
    (p : FrameAt img s 0x460 1 (v::vs)) (low : v.toNat < memoryLimit σ)
    (aAt : FrameAt img a 0x461 0 (gpr s 5::v::vs)) (push : Compiled.Pushed s a 0x461 (gpr s 5))
    (bAt : Placed img b 0x4b2) (body : Compiled.Route appendCode a b)
    (m : Steady a b) (modif : Modified a b d.length n) (result : Assembled b d raw n)
    (update : Binary.Change s a (stackPtr a).toNat (stackPtr s).toNat) :
    ∃ t, Appended s t d raw n := by
  have bound : bufferEnd ≤ (stackPtr a).toNat :=
    Nat.le_trans (by decide : bufferEnd ≤ floor) aAt.bank.free.low
  have same : stackPtr b = stackPtr a := m 4 (by decide)
  have bank := aAt.bank.next same modif.delta bound
  obtain ⟨u,pu,pop⟩ := restore4b2 file ⟨bAt,bank⟩
  obtain ⟨t,r,ip⟩ := return4b3 file pu low
  have path : LocalPath appendCode s t :=
    .cons (by rw [Member,p.rip]; decide) push.step
      (body.forget.join (.cons (by rw [Member,bAt.rip]; decide) pop.step
        (.cons (by rw [Member,pu.rip]; decide) r.step (.nil _))))
  have checked : Compiled.incoming t.RIP = 0 → Compiled.Route appendCode s t := fun dead =>
    .cons (by rw [Member,p.rip]; decide) push.checked
      (body.join (.cons (by rw [Member,bAt.rip]; decide) pop.checked
        (.cons (by rw [Member,pu.rip]; decide) (r.checked dead) (.nil _))))
  have mem := r.mem.trans pop.mem
  have lb : usedAddr.toNat ≤ (stackPtr a).toNat :=
    Nat.le_trans (by decide : usedAddr.toNat ≤ bufferEnd) bound
  have ub : bufferEnd ≤ (stackPtr s).toNat :=
    Nat.le_trans (by decide : bufferEnd ≤ floor) p.bank.free.low
  have ch := (update.expand lb (Nat.le_refl _)).then
    (modif.delta.expand (Nat.le_refl _) ub)
  refine ⟨t,path,checked,r.ready,ip.trans p.bank.top.symm,?_,saved push m pop r,ch.then (.still mem),
    ?_,?_,?_,?_,?_⟩
  · rw [r.rsp,pop.rsp,same,push.sp,pushAddr,show BitVec.ofNat 64 (8*1) = 8 by rfl,BitVec.sub_add_cancel]
  · intro y above below
    rw [mem,modif.delta.other y (.inr above),update.other y (.inl (push.sp.symm ▸ below))]
  · intro fail
    rw [mem,modif.rejected fail,push.mem]
  · rw [mem,result.count]
  · rw [mem]; exact result.bytes
  · rw [r.keep 0 (by decide),pop.keep 0 (by decide),result.result]

end JobChannel.Controller
