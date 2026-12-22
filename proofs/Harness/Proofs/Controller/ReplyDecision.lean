import Harness.Proofs.Controller.ReplyClass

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
variable [DataModel σ] {pipe : Harness.Pipe} {rs : List Signal} {out : Harness.Transfer} {z : Stop σ}
variable {r : ReplyHead} {ed : Edition} {cfg : Harness.Config}

theorem ordinary (f : inputMain.found img) (p : FrameAt img s 0x16c 2 vs)
    (tag : octet s 0 = r.tag.toBitVec) (size : gpr s 7 = word r.size) :
    ∃ t, Compiled.Cursor inputMain s t (if r.accept then 0x183 else 0x1b0) ∧
      Keep s t [0,13] ∧ gpr t 13 = 1 := by
  obtain ⟨a,ha,ea⟩ := at16c (Compiled.start (p.site f))
  obtain ⟨b,hb,eb,test⟩ := at172 ha
  obtain ⟨c,hc,ec⟩ := at174 hb
  have al : octet a 0 = r.tag.toBitVec := by rw [octet,ea]; exact tag
  rw [test,al] at hc
  have regs := ec.trans (eb.trans ea)
  have kept : Keep s c [13] := by
    intro j off
    simp only [List.mem_singleton] at off
    rw [regs]; simp only [setReg,off,↓reduceIte]
  have bad : gpr c 13 = 1 := by rw [regs]; rfl
  by_cases yes : r.tag = 0x11
  · have eq : (r.tag.toBitVec == 0x11) = true := tagSame _ 0x11 yes
    rw [eq,ite_eq_right (by decide)] at hc
    obtain ⟨t,tail,keep⟩ := validSize f (p.move hc (kept 4 (by decide)))
      ((kept 7 (by decide)).trans size)
    simp only [ReplyHead.accept,yes,true_and]
    refine ⟨t,hc.join tail,?_,(keep 13 (by decide)).trans bad⟩
    intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    exact (keep j (by simpa using free.1)).trans (kept j (by simpa using free.2))
  · have ne : (r.tag.toBitVec == 0x11) = false := tagDifferent _ 0x11 yes
    rw [ne,ite_eq_left (by decide)] at hc
    simp only [ReplyHead.accept,yes,false_and,↓reduceIte]
    exact ⟨c,hc,fun j free => kept _ (fun member => free (List.mem_cons_of_mem _ member)),bad⟩

theorem classify (f : inputMain.found img) (p : FrameAt img s 0x164 2 vs)
    (tag : octet s 0 = r.tag.toBitVec) (size : gpr s 7 = word r.size) (io : gpr s 13 = 2) :
    ∃ t, Compiled.Cursor inputMain s t (if r.accept then 0x183 else 0x1b0) ∧
      Keep s t [0,13] ∧ gpr t 13 = (if r.failure then 2 else 1) := by
  obtain ⟨a,path,regs⟩ := isFailure f p tag size
  by_cases fail : r.failure
  · have no : ¬ r.accept := by
      intro ok
      have eq := fail.1.symm.trans ok.1
      contradiction
    rw [ite_eq_left fail] at path
    rw [ite_eq_right no,ite_eq_left fail]
    exact ⟨a,path,fun j _ => congrFun regs j,by rw [regs,io]⟩
  · rw [ite_eq_right fail] at path ⊢
    have sp : stackPtr a = stackPtr s := congrFun regs 4
    have al : octet a 0 = r.tag.toBitVec := by rw [octet,regs]; exact tag
    obtain ⟨t,tail,keep,val⟩ := ordinary f (p.move path sp) al ((congrFun regs 7).trans size)
    exact ⟨t,path.join tail,fun j ok => (keep j ok).trans (congrFun regs j),val⟩

end JobChannel.Controller
