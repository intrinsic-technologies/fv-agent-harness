import Harness.Proofs.ProcessWorkRunWriteZero
import Harness.Proofs.ProcessToolsFullResultOps
import Harness.Proofs.ProcessToolsUnwind
import Harness.Proofs.ProcessResultsRoute

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Harness.Proofs.ProcessWorkRun.Child
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessTools
open ToolsShared
open ToolsElf (fullCode fullFound)
open ProcessResults (Route)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t : CPU}

structure WriteStack (s : CPU) : Prop where
  live : Loaded s.external
  range : 0x103ef0000 ≤ (stackPtr s).toNat ∧ (stackPtr s).toNat + 48 ≤ 0x103ff0000
  words : ∃ a b c d, StackWords s.external (stackPtr s + 8) [a,b,c,d,pcAt 0x21b7]

theorem WriteStack.keep (h : WriteStack s) (mem : t.external = s.external)
    (sp : stackPtr t = stackPtr s) : WriteStack t := by
  constructor
  · rw [mem]; exact h.live
  · rw [sp]; exact h.range
  · rw [mem,sp]; exact h.words

structure Offer (s : CPU) : Prop extends WriteStack s where
  site : Binary.Site fullCode s 0x1060
  writer : gpr s 3 = 1

private theorem unwind (h : WriteStack s) (site : Binary.Site fullCode s 0x1115) :
    ∃ t, Route s t ∧ ReadyToStep t ∧ t.RIP = pcAt 0x21b7 ∧ Loaded t.external := by
  obtain ⟨x1,x2,x3,x4,words⟩ := h.words
  obtain ⟨low,high⟩ := h.range
  have addr {p : Word} (base : 0x103ef0000 ≤ p.toNat) (top : p.toNat + 8 ≤ 0x103ff0000) :
      (p+8).toNat = p.toNat + 8 ∧ Area p 8 :=
    ⟨BitVec.toNat_add_of_lt (by change p.toNat + 8 < _; omega),.inr ⟨base,top⟩⟩
  obtain ⟨p1,_⟩ := addr (p := stackPtr s) low (by omega)
  obtain ⟨p2,l1⟩ := addr (p := stackPtr s+8) (by omega) (by omega)
  obtain ⟨p3,l2⟩ := addr (p := stackPtr s+8+8) (by omega) (by omega)
  obtain ⟨p4,l3⟩ := addr (p := stackPtr s+8+8+8) (by omega) (by omega)
  obtain ⟨p5,l4⟩ := addr (p := stackPtr s+8+8+8+8) (by omega) (by omega)
  obtain ⟨_,l5⟩ := addr (p := stackPtr s+8+8+8+8+8) (by omega) (by omega)
  obtain ⟨a,p,ga⟩ := Installer.Full.at1115 site.tracked
  have start : Unwind fullCode s a 0x1119 (stackPtr s+8) [x1,x2,x3,x4,pcAt 0x21b7] :=
    ⟨p,by rw [p.mem]; exact h.live,congrFun ga 4,by rw [p.mem]; exact words⟩
  obtain ⟨b,q,_⟩ := start.pop 0x111a 3 1
    (pop_r64_effect_step_data 0x100001119 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100001119 0x5b (by decide)) rfl rfl rfl (area := l1)
  obtain ⟨c,g,_⟩ := q.pop 0x111c 14 2
    (pop_r64_rex_effect_step_data 0x10000111a 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000111a 0x41 0x5e (by decide) (by decide)) rfl rfl rfl (area := l2)
  obtain ⟨d,o,_⟩ := g.pop 0x111e 15 2
    (pop_r64_rex_effect_step_data 0x10000111c 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000111c 0x41 0x5f (by decide) (by decide)) rfl rfl rfl (area := l3)
  obtain ⟨z,r,_⟩ := o.pop 0x111f 5 1
    (pop_r64_effect_step_data 0x10000111e 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000111e 0x5d (by decide)) rfl rfl rfl (area := l4)
  obtain ⟨w,pt,gw⟩ := Installer.Full.at111f r.cursor
  have last : Unwind fullCode s w 0x1122 (stackPtr s+8+8+8+8+8) [pcAt 0x21b7] :=
    ⟨pt,by rw [pt.mem]; exact h.live,(congrFun gw 4).trans r.sp,
      by rw [pt.mem,← r.cursor.mem]; exact r.saved⟩
  obtain ⟨t,path,ready,ip,_,mem,_⟩ := last.back rfl rfl (area := l5)
  exact ⟨t,.ofLocal path,ready,ip,by rw [mem]; exact h.live⟩

theorem WriteStack.branch (h : WriteStack s) (site : Binary.Site fullCode s 0x1074)
    (fd : gpr s 3 = 1) (retry : gpr s 0 ≠ 0xfffffffffffffff5) :
    ∃ t, Route s t ∧ (Offer t ∨ ReadyToStep t ∧ t.RIP = pcAt 0x21b7 ∧ Loaded t.external) := by
  have leave {a : CPU} (path : ToolsTrace.Cursor fullCode s a 0x1115)
      (sp : gpr a 4 = gpr s 4) :
      ∃ t, Route s t ∧ (Offer t ∨ ReadyToStep t ∧ t.RIP = pcAt 0x21b7 ∧ Loaded t.external) := by
    obtain ⟨t,back,done⟩ := unwind (h.keep path.mem sp) path.toSite
    exact ⟨t,(Route.ofLocal path.route).join back,.inr done⟩
  by_cases zero : gpr s 0 = 0
  · obtain ⟨_,path,sp⟩ := Wire.writeZero site zero
    exact leave path sp
  obtain ⟨a,p,g⟩ := Installer.Full.classify site retry zero
  by_cases neg : (gpr s 0).msb = true
  · rw [ite_eq_left neg] at p
    obtain ⟨t,path,_,keep⟩ := Installer.Full.failed p (by rw [g]; rfl)
    exact leave path ((keep 4 (by decide)).trans (congrFun g 4))
  rw [ite_eq_right neg] at p
  obtain ⟨b,count,_,keep⟩ := Installer.Full.count p
  obtain ⟨t,path,regs⟩ := Installer.Full.testCount count
  have sp : gpr t 4 = gpr s 4 :=
    (congrFun regs 4).trans ((keep 4 (by decide)).trans (congrFun g 4))
  by_cases short : (gpr b 8).toNat < (gpr b 9).toNat
  · rw [ite_eq_left short] at path
    refine ⟨t,.ofLocal path.route,.inl ⟨h.keep path.mem sp,path.toSite,?_⟩⟩
    exact (congrFun regs 3).trans ((keep 3 (by decide)).trans ((congrFun g 3).trans fd))
  rw [ite_eq_right short] at path
  exact leave path sp

end Harness.Proofs.ProcessWorkRun.Child
