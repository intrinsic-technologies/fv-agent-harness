import Harness.Proofs.ProcessToolsFullResultOps
import Harness.Proofs.ProcessToolsFullOffer

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessTools.Installer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller (word natWord)
open ToolsShared ToolsArgs ToolsEffects
open ToolsElf (fullCode)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t u y b : CPU} {e : Entry} {fd : Word} {k : Nat}

structure Finished (y t : CPU) (result : Word) : Prop extends FullFrame y t where
  site : Binary.Site fullCode t 0x1115
  value : gpr t 8 = result

private theorem Offered.classify (h : Offered y u e fd k) (post : Resumed u b)
    (retry : gpr b 0 ≠ 0xfffffffffffffff5) (nz : gpr b 0 ≠ 0) :
    ∃ s, ToolsTrace.Cursor fullCode b s (if (gpr b 0).msb then 0x10e8 else 0x10dc) ∧
      gpr s 0 = gpr b 0 ∧ gpr s 1 = 1 ∧
      ∀ d ∈ unchangedRegs, gpr s d = gpr u d := by
  have entry : Binary.Site fullCode b 0x1074 :=
    ⟨post.ready,by rw [post.ip,h.site.rip]; rfl,h.site.wide,
      CodeIn.of_external_eq post.mem h.site.text⟩
  obtain ⟨s,p,g⟩ := Full.classify entry retry nz
  refine ⟨s,p,by rw [g]; rfl,by rw [g]; rfl,?_⟩
  intro d hd
  have ne : d ≠ 1 := by intro eq; subst d; exact (by decide : (1 : Reg) ∉ unchangedRegs) hd
  rw [g,setReg,ite_eq_right ne]
  exact post.regs d hd

private theorem Offered.frame (h : Offered y u e fd k) (post : Resumed u b)
    (mem : t.external = b.external)
    (keep : ∀ j ∈ ([4,5,12,13] : List Reg), gpr t j = gpr u j) : FullFrame y t :=
  ⟨by rw [mem,post.mem]; exact h.diff,by rw [mem,post.mem]; exact h.stack,
    (keep 4 (by decide)).trans h.sp,(keep 5 (by decide)).trans h.bp,
    (keep 12 (by decide)).trans h.saved12,(keep 13 (by decide)).trans h.saved13⟩

theorem Offered.failure (h : Offered y u e fd k) (post : Resumed u b)
    (retry : gpr b 0 ≠ 0xfffffffffffffff5) (neg : (gpr b 0).msb = true) :
    ∃ t, Path OffGate b t ∧ Finished y t (gpr b 0) := by
  have nz : gpr b 0 ≠ 0 := by
    intro z
    rw [z] at neg
    exact (by decide : (0#64).msb ≠ true) neg
  obtain ⟨s,p,val,one,kept⟩ := h.classify post retry nz
  rw [ite_eq_left neg] at p
  obtain ⟨t,q,ret,keep⟩ := Full.failed p one
  refine ⟨t,.early (.ofLocal q.route),h.frame post q.mem ?_,q.toSite,ret.trans val⟩
  intro d hd
  have incl : ∀ d ∈ ([4,5,12,13] : List Reg), d ∈ unchangedRegs := by decide
  exact (keep d hd).trans (kept d (incl d hd))

theorem Offered.success (h : Offered y u e fd k) (post : Resumed u b)
    (entry : e ∈ manifest) (retry : gpr b 0 ≠ 0xfffffffffffffff5)
    (neg : (gpr b 0).msb = false) (pos : 0 < (gpr b 0).toNat)
    (le : (gpr b 0).toNat ≤ e.size-k) :
    ∃ t, Path OffGate b t ∧
      (Writing y t e fd 0x1060 (k+(gpr b 0).toNat) ∨
       (k+(gpr b 0).toNat = e.size ∧ Finished y t (word e.size))) := by
  have nz : gpr b 0 ≠ 0 := by intro z; rw [z] at pos; exact (by decide : ¬ 0 < (0#64).toNat) pos
  obtain ⟨s,p,val,_,kept⟩ := h.classify post retry nz
  rw [neg,ite_eq_right (by decide)] at p
  obtain ⟨a,q,count,keep⟩ := Full.count p
  obtain ⟨t,path,eq⟩ := Full.testCount q
  have regs : ∀ j ∈ ([3,4,5,9,10,12,13,14] : List Reg), gpr t j = gpr u j := by
    intro j hj
    have incl : ∀ j ∈ ([3,4,5,9,10,12,13,14] : List Reg), j ∈ unchangedRegs := by decide
    exact (congrFun eq j).trans ((keep j hj).trans (kept j (incl j hj)))
  have saved : FullFrame y t := by
    refine h.frame post path.mem ?_
    intro j hj
    have incl : ∀ j ∈ ([4,5,12,13] : List Reg), j ∈ ([3,4,5,9,10,12,13,14] : List Reg) := by decide
    exact regs j (incl j hj)
  have small := (fileRange entry).2.1
  have lt := h.remaining
  have limit : gpr a 9 = word e.size := (congrFun eq.symm 9).trans ((regs 9 (by decide)).trans h.total)
  have acc : (gpr a 8).toNat = k+(gpr b 0).toNat := by
    rw [count,val,kept 8 (by decide),h.progress,
      BitVec.toNat_add_of_lt (by rw [natWord (by omega)]; omega),natWord (by omega)]
  have value : gpr t 8 = word (k+(gpr b 0).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [eq,acc,natWord (by omega)]
  rw [acc,limit,natWord (by omega)] at path
  by_cases more : k+(gpr b 0).toNat < e.size
  · rw [ite_eq_left more] at path
    exact ⟨t,.early (.ofLocal path.route),.inl ⟨saved,path.toSite,(regs 9 (by decide)).trans h.total,
      (regs 10 (by decide)).trans h.data,(regs 3 (by decide)).trans h.out,value,
      (regs 14 (by decide)).trans h.pollfd,more⟩⟩
  · rw [ite_eq_right more] at path
    have done : k+(gpr b 0).toNat = e.size := by omega
    rw [done] at value
    exact ⟨t,.early (.ofLocal path.route),.inr ⟨done,saved,path.toSite,value⟩⟩

end JobChannel.HTTPS.Agent.ProcessTools.Installer
