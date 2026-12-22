import Harness.Proofs.ServiceHistoryFieldState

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
theorem Regs.write (h : Regs s t n k allow) {reg : Reg} {v : Word}
    (e : gpr u = setReg (gpr t) reg v) (free : reg ∉ preserved := by decide) :
    Regs s u n k allow := by
  apply h.keep
  intro j hj
  have ne : j ≠ reg := fun eq => free (eq ▸ hj)
  rw [e,setReg,ite_eq_right ne]

theorem Run.write (h : Run s t pc stop n k allow xs) (p : Cursor code t u i)
    {reg : Reg} {v : Word} (e : gpr u = setReg (gpr t) reg v)
    (free : reg ∉ preserved := by decide) (ns : (4 : Reg) ≠ reg := by decide) :
    Run s u i stop n k allow xs :=
  ⟨h.toActive.move p (by rw [e,setReg,ite_eq_right ns]),h.regs.write e free,p.mem.symm ▸ h.rem⟩

theorem fetch [Separate σ] (h : Run s t 0x2aa0 stop n k allow (ch :: xs))
    (len : dword t 0 = word32 (ch :: xs).length) :
    ∃ u, Run s u 0x2ab5 stop n k allow xs ∧ octet u 1 = ch.toBitVec := by
  obtain ⟨p,v,bound⟩ := h.rem
  have loc : gpr t 12 + 0 = gpr s 7 := by rw [h.regs.cur,wordZero]
  obtain ⟨a,pa,ga⟩ := at2aa0 h.toSite.start
    (by rw [loc]; exact h.saved.live.read (.inl v.pointer))
  rw [loc,v.ptr] at ga
  obtain ⟨b,pb,gb⟩ := at2aa4 pa
  have ab := h.toActive.move pb (by rw [gb,ga]; rfl)
  have ptr : gpr b 12 + 0 = gpr s 7 := by rw [gb,ga]; exact loc
  obtain ⟨c,w⟩ := at2aa8 pb.toSite (by rw [ptr]; exact ab.saved.live.write v.pointer)
  have ac := ab.put found w (by rw [ptr]; exact v.pointer)
    (by rw [ptr]; unfold Span; intros; right; omega)
  have first : c.external = memStore t.external (gpr s 7) (p + word 1) := by
    rw [w.mem,ptr,pb.mem,gb,ga]; rfl
  have d : Delta t.external c.external (Span (gpr s 7) 8) :=
    first.symm ▸ storeDelta _ t _ v.pointer
  have input := v.read.move d (by have := v.stack; have := v.query; unfold Span; intros; omega)
  have src := ac.saved.live.source input.data input.range
  have ec : gpr c 1 = p := by rw [w.regs,gb,ga]; rfl
  obtain ⟨d,pd,gd⟩ := at2aac ac.toSite.start (by rw [ec]; exact src.read 0 (by simp))
  have one : octet d 1 = ch.toBitVec := by
    rw [octet,gd,ec]
    change (mergeGPR 8 (memLoad c.external (bump p 0) 8) p).setWidth 8 = _
    rw [narrow,resident8 src.data 0 (by simp)]; rfl
  obtain ⟨e,pe,ge⟩ := at2aae pd
  have ae := ac.move pe (by rw [ge,gd]; rfl)
  have count : gpr e 12 = gpr s 7 := by rw [ge,gd,w.regs,gb,ga]; exact h.regs.cur
  obtain ⟨u,q⟩ := at2ab0 pe.toSite (by rw [count]; exact ae.saved.live.write v.count)
  have au := ae.put found q (by rw [count]; exact v.count)
    (by have := v.next; rw [count]; unfold Span; intros; right; omega)
  have size : dword d 0 = word32 (xs.length+1) := by rw [dword,gd,w.regs,gb,ga]; exact len
  have n' : dword e 0 = word32 xs.length := by
    rw [dword,ge,size,Controller.UTF8.decrease]; exact low32 _
  have out := v.update (xs := [ch]) (ys := xs) h.saved.live s (m' := u.external)
    (by rw [q.mem,count,n',pe.mem,first]; rfl)
  refine ⟨u,⟨au,?_,bump p 1,out.1,advanceEnd (xs := [ch]) (ys := xs) v bound⟩,?_⟩
  · have rc : Regs s c n k allow :=
      ((h.regs.write ga).write gb).keep (fun _ _ => by rw [w.regs])
    exact ((rc.write gd).write ge).keep (fun _ _ => by rw [q.regs])
  · rw [octet,q.regs,ge]; exact one

theorem checkLimit (h : Run s t 0x2ac7 stop n k allow xs) (value : octet t 1 = ch.toBitVec) :
    if n = 0 then ∃ u, Active code s u 0x2bb5 ∧ gpr u 14 = 0
    else ∃ u, Run s u 0x2ad3 stop (n-1) (k+1) allow xs ∧ octet u 1 = ch.toBitVec := by
  obtain ⟨a,pa,ga⟩ := at2ac7 h.toSite.start
  obtain ⟨b,pb,gb,fb⟩ := at2aca pa
  obtain ⟨u,pu,gu⟩ := at2acd pb
  have used : dword a 13 = word32 (k+1) := by
    rw [dword,ga,h.regs.used]
    change ((word32 k + 1).setWidth 64).setWidth 32 = _
    rw [low32]; unfold Controller.word32; rw [BitVec.ofNat_add]; rfl
  have cap : dword a 15 = word32 (k+n) := by rw [dword,ga]; exact h.regs.cap
  have small := h.regs.small
  rw [fb,used,cap,natWord32 (by omega),natWord32 (by omega)] at pu
  have sp : gpr u 4 = gpr t 4 := by rw [gu,gb,ga]; rfl
  have z : gpr u 14 = 0 := by rw [gu,gb,ga]; exact h.regs.zero
  split
  · rename_i nil
    rw [decide_eq_false (by omega)] at pu
    exact ⟨u,h.toActive.move pu sp,z⟩
  · rename_i pos
    rw [decide_eq_true (by omega)] at pu
    refine ⟨u,⟨h.toActive.move pu sp,⟨?_,?_,?_,?_,z,by omega⟩,pu.mem.symm ▸ h.rem⟩,?_⟩
    · rw [gu,gb,ga]; exact h.regs.cur
    · rw [show k+1+(n-1) = k+n by omega,dword,gu,gb]; exact cap
    · rw [dword,gu,gb]; exact used
    · rw [dword,gu,gb,ga]; exact h.regs.flag
    · rw [octet,gu,gb,ga]; exact value

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Field
