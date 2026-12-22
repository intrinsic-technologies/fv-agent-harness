import Harness.Proofs.Controller.UtfRejectLoop
import Harness.Proofs.Controller.UtfStack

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

namespace UTF8
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ch y₀ b₀ : UInt8} {ys rest tail : Bytes}

variable [StackModel σ]

structure Verdict (s t : X86.State σ) (result : Word) : Prop where
  path : LocalPath utfCode s t
  checked : Compiled.incoming t.RIP = 0 → Compiled.Route utfCode s t
  ready : ReadyToStep t
  rip : t.RIP = stackTop s
  sp : stackPtr t = stackPtr s + 8
  saved : ∀ j ∈ preserved, gpr t j = gpr s j
  value : gpr t 0 = result
  memory : t.external = memStore s.external (pushAddr s) (gpr s 5)
  delta : Binary.Change s t (pushAddr s).toNat (stackPtr s).toNat

abbrev Accepted (s t : X86.State σ) := Verdict s t 1

omit [StackModel σ] [DataModel σ] in
theorem saved (h : Compiled.Pushed s a 0x9f1 (gpr s 5)) (m : Fixed a b)
    (pop : Compiled.Restored b u 5 (gpr s 5)) (r : Compiled.Retired u t) :
    ∀ j ∈ preserved, gpr t j = gpr s j := by
  intro j ok
  have all : j ≠ 4 ∧ (j = 5 ∨ j ∉ ([0,1,2,5,6,7,8,9] : List Reg)) := by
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

theorem checkBody (h : Site utfCode s 0x9f1) (src : ByteSource s (gpr s 7) raw)
    (len : dword s 6 = word32 raw.length) (bound : raw.length < 2^32) :
    ∃ t, Compiled.Cursor utfCode s t 0xaf8 ∧ Fixed s t ∧ gpr t 0 = if Harness.text raw then 1 else 0 := by
  by_cases valid : Harness.text raw = true
  · rw [ite_eq_left valid]
    exact body h src len bound valid
  rw [ite_eq_right valid]
  obtain ⟨c,pc,fc,scan⟩ := startCheck h src len bound
  exact (rejectLoop pc.toSite scan valid).before pc fc

variable [Separate σ]

theorem validate (file : utfCode.found img) (p : FrameAt img s 0x9f0 (n+1) (v::vs))
    (low : v.toNat < memoryLimit σ) (src : ByteSource s (gpr s 7) raw)
    (off : (gpr s 7).toNat + raw.length ≤ (pushAddr s).toNat)
    (len : dword s 6 = word32 raw.length) (bound : raw.length < 2^32) :
    ∃ t, Verdict s t (if Harness.text raw then 1 else 0) := by
  obtain ⟨a,pa,push⟩ := save9f0 file p
  obtain ⟨_,delta⟩ := down p push
  rw [← push.sp] at off
  have bytes : ByteSource a (gpr a 7) raw := by
    rw [push.keep 7 (by decide)]
    exact src.move delta off (Nat.le_of_lt (stackPtr a).isLt)
  obtain ⟨b,path,keep,ok⟩ :=
    checkBody (pa.site file) bytes ((push.keep.dword 6 (by decide)).trans len) bound
  have same : stackPtr b = stackPtr a := keep 4 (by decide)
  have pb := pa.move path same
  obtain ⟨u,pu,pop⟩ := restoreaf8 file pb
  obtain ⟨t,r,ip⟩ := returnaf9 file pu low
  have route : LocalPath utfCode s t :=
    .cons (by rw [Member,p.rip]; decide) push.step
      (path.route.join (.cons (by rw [Member,pb.rip]; decide) pop.step
        (.cons (by rw [Member,pu.rip]; decide) r.step (.nil _))))
  have checked : Compiled.incoming t.RIP = 0 → Compiled.Route utfCode s t := fun dead =>
    .cons (by rw [Member,p.rip]; decide) push.checked
      (path.encoded.join (.cons (by rw [Member,pb.rip]; decide) pop.checked
        (.cons (by rw [Member,pu.rip]; decide) (r.checked dead) (.nil _))))
  have mem := (r.mem.trans pop.mem).trans path.mem
  rw [push.sp] at delta
  refine ⟨t,route,checked,r.ready,ip.trans p.bank.top.symm,?_,saved push keep pop r,?_,
    mem.trans push.mem,delta.then (.still mem)⟩
  · rw [r.rsp,pop.rsp,same,push.sp,pushAddr,show BitVec.ofNat 64 (8*1) = 8 by rfl,
      BitVec.sub_add_cancel]
  · rw [r.keep 0 (by decide),pop.keep 0 (by decide),ok]

theorem accepts (file : utfCode.found img) (p : FrameAt img s 0x9f0 (n+1) (v::vs))
    (low : v.toNat < memoryLimit σ) (src : ByteSource s (gpr s 7) raw)
    (off : (gpr s 7).toNat + raw.length ≤ (pushAddr s).toNat)
    (len : dword s 6 = word32 raw.length) (bound : raw.length < 2^32)
    (valid : Harness.text raw = true) : ∃ t, Accepted s t := by
  have result := validate file p low src off len bound
  rw [ite_eq_left valid] at result
  exact result

end UTF8

end JobChannel.Controller
