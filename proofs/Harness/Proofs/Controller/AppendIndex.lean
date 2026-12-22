import Harness.Proofs.Controller.Index
import Harness.Proofs.Controller.AppendBody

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

structure Copy (img : ByteArray) (origin : X86.State σ) (x : Word) (pos n i : Nat)
    (s : X86.State σ) : Prop where
  placed : Placed img s (appendPc n i)
  keep : Keep origin s [0,9,10]
  src : gpr s 7 = x
  dst : gpr s 8 = requestAddr
  start : gpr s 1 = word pos
  len : gpr s 2 = word n
  arg : dword s 6 = word32 n
  cur : gpr s 0 = word i

theorem Copy.load (h : Copy img origin x pos n i s) :
    gpr s 7 + (gpr s 0 <<< 0) + 0 = bump x i := by
  rw [h.src,h.cur,BitVec.shiftLeft_zero,plus_zero]; rfl

theorem Copy.addr (h : Copy img origin x pos n i s)
    {value : Word} (r : gpr a = setReg (gpr s) 9 value)
    (e : gpr b = setReg (gpr a) 10 (((gpr a 1 + (gpr a 0 <<< 0) + 0).setWidth 32).setWidth 64))
    (fit : pos+i < 2^32) :
    gpr b 10 + (gpr b 8 <<< 0) + 0 = bump (bump requestAddr pos) i := by
  rw [e,r]
  change ((gpr s 1 + (gpr s 0 <<< 0) + 0).setWidth 32).setWidth 64 +
    (gpr s 8 <<< 0) + 0 = _
  rw [h.start,h.cur,h.dst]
  exact destination fit

variable [DataModel σ]

theorem advance (h : Site appendCode s 0x49d) (cur : gpr s 0 = word i)
    (len : gpr s 2 = word n) (lt : i < n) (fit : n < 2^64) :
    ∃ t, Compiled.Cursor appendCode s t (appendPc n (i+1)) ∧ gpr t = setReg (gpr s) 0 (word (i+1)) := by
  obtain ⟨a,pa,ea⟩ := at49d (Compiled.start h)
  obtain ⟨b,pb,eb,cmp⟩ := at4a0 pa
  obtain ⟨t,pt,et⟩ := at4a3 pb
  rw [cmp,ea] at pt
  change Compiled.Cursor appendCode s t (if !(gpr s 2 == gpr s 0 + 1) then 0x490 else 0x4a5) at pt
  rw [cur,len,choose_next lt fit] at pt
  exact ⟨_,pt,by rw [et,eb,ea,cur,successor]⟩

omit [DataModel σ] in
theorem Copy.next (h : Copy img origin x pos n i s)
    {value addr : Word} (r : gpr a = setReg (gpr s) 9 value)
    (e : gpr b = setReg (gpr a) 10 addr) (st : gpr u = gpr b)
    (next : gpr t = setReg (gpr u) 0 (word (i+1)))
    (go : Placed img t (appendPc n (i+1))) :
    Copy img origin x pos n (i+1) t := by
  rw [st,e,r] at next
  refine ⟨go,?_,by rw [next]; exact h.src,by rw [next]; exact h.dst,by rw [next]; exact h.start,
    by rw [next]; exact h.len,by rw [dword,next]; exact h.arg,by rw [next]; rfl⟩
  intro j ok
  have saved := h.keep j ok
  rw [next]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
  simp only [setReg,ok.1,ok.2.1,ok.2.2,↓reduceIte]
  exact saved

end JobChannel.Controller
