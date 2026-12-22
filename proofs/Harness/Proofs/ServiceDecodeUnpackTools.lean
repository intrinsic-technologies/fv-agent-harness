import Harness.Proofs.ServiceDecodeUnpackChild
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

namespace Fields
variable {bits : BitVec 32} {ks : List Nat}

variable [Separate σ] [StackModel σ]

theorem lastChild (p : Valid s t 0x458b bits) (kind : dword t 1 = BitVec.ofNat 32 n)
    (small : n < 32) :
    ∃ u, Pass s u bits (n == 1) ∧ u.external = t.external := by
  obtain ⟨a,ha,ga⟩ := x458b p.site.start
  rw [BitVec.xor_self] at ga
  obtain ⟨b,hb,gb,fb⟩ := x458d ha
  obtain ⟨c,hc,gc⟩ := x4590 hb
  have tag : dword a 1 = BitVec.ofNat 32 n := by rw [dword,ga]; exact kind
  have zero : gpr b 0 = 0 := by rw [gb,ga]; rfl
  rw [fb,tag,zero,show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,beq32 (by omega) (by decide)] at gc
  obtain ⟨d,hd,gd⟩ := x4593 hc
  have pd := p.toAt.later hd (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
  have valid : Valid s d 0x45af bits := ⟨pd,by rw [gd,gc,gb,ga]; exact p.strings,
    by rw [gd,gc,gb,ga]; exact p.tableBase,by rw [dword,gd,gc,gb,ga]; exact p.current⟩
  obtain ⟨u,pu,mem⟩ := finishTest (ok := n == 1) valid (by
    rw [dword,gd,gc]; cases n == 1 <;> rfl)
  exact ⟨u,pu,mem.trans hd.mem⟩

theorem childLoop (p : Traversal s t 0x4572 stop i bits)
    (h : Children s.external stop i ks) (lt : i < stop) (upper : stop ≤ 65537) :
    ∃ u, Pass s u bits (ks.all (· == 1)) ∧ u.external = t.external := by
  induction h generalizing t with
  | nil => omega
  | @cons i j n ks hd tail ih =>
    obtain ⟨a,pa,ma,kind,idx⟩ := readChild p hd
    unfold kindPC at pa
    rw [List.all_cons]
    by_cases obj : (n == 1) = true
    · rw [ite_eq_left obj] at pa
      obtain ⟨b,pb,mb,keep⟩ := nextChild pa hd upper idx
      rw [obj,Bool.true_and]
      unfold siblingPC at pb
      by_cases more : j < stop
      · rw [decide_eq_true more] at pb
        obtain ⟨u,pu,mu⟩ := ih pb more
        exact ⟨u,pu,mu.trans (mb.trans ma)⟩
      rw [decide_eq_false more] at pb
      have empty := tail.range.2.mp (Nat.le_antisymm tail.range.1 (by omega))
      obtain ⟨u,pu,mu⟩ := lastChild pb.toValid (keep.trans kind) hd.small
      rw [obj] at pu
      rw [empty,List.all_nil]
      exact ⟨u,pu,mu.trans (mb.trans ma)⟩
    rw [ite_eq_right obj] at pa
    obtain ⟨u,pu,mu⟩ := lastChild pa.toValid kind hd.small
    have fail : (n == 1) = false := Bool.eq_false_iff.mpr obj
    rw [fail] at pu ⊢
    exact ⟨u,pu,mu.trans ma⟩

theorem childStart (p : At s t 0x4557)
    (h : Header s.external i stop n) (children : Children s.external stop (i+1) ks)
    (saved : (memLoad t.external (frameAt s 48) 64).setWidth 32 = bits)
    (offset : memLoad t.external (frameAt s 64) 64 = rowIndex i)
    (strings : gpr t 14 = decoded) (pos : dword t 15 = BitVec.ofNat 32 i) :
    ∃ u, Pass s u bits (ks.all (· == 1)) ∧ u.external = t.external := by
  have := h.bound
  have := h.step
  obtain ⟨a,ha,ga⟩ := x4557 p.site.start
  rw [pos,show BitVec.ofNat 32 i + 1 = BitVec.ofNat 32 (i+1) from
    (BitVec.ofNat_add i 1).symm] at ga
  obtain ⟨b,hb,gb,_⟩ := x455a ha
  have pb := p.later hb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨c,hc,gc⟩ := x4561 pb.site.start (pb.localRead 64 (by decide))
  rw [pb.frame 64,hb.mem,offset] at gc
  have pc := pb.later hc (by rw [gc]; rfl) (by rw [gc]; rfl)
  have loc : gpr c 6 + (gpr c 0 <<< (2 : Nat)) + 4 = cell i 4 := by rw [gc,gb]; rfl
  obtain ⟨d,hd,gd⟩ := x4565 pc.site.start
    (pc.loaded.read (loc.symm ▸ cell_area (by omega) (by decide)))
  rw [loc,pc.table (by omega) (by decide),show memLoad _ _ 32 = _ from h.next] at gd
  obtain ⟨e,he,ge,fe⟩ := x4569 hd
  obtain ⟨f,hf,gf⟩ := x456c he
  have idx : dword d 15 = BitVec.ofNat 32 (i+1) := by rw [dword,gd,gc,gb,ga]; exact low32 _
  have limit : dword d 0 = BitVec.ofNat 32 stop := by rw [dword,gd]; exact low32 _
  rw [fe,idx,limit,u32_nat (by omega),u32_nat (by omega)] at hf
  have pf := pc.later hf (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl)
  have mf := hf.mem.trans (hc.mem.trans hb.mem)
  by_cases full : i+1 < stop
  · rw [decide_eq_true full] at pf
    obtain ⟨g,hg,gg⟩ := x456e pf.site.start (pf.localRead 48 (by decide))
    rw [pf.frame 48,mf] at gg
    have pg := pf.later hg (by rw [gg]; rfl) (by rw [gg]; rfl)
    have scan : Traversal s g 0x4572 stop (i+1) bits :=
      ⟨⟨pg,by rw [gg,gf,ge,gd,gc,gb,ga]; exact strings,by rw [gg,gf,ge,gd,gc,gb]; rfl,
        by rw [dword,gg]; exact saved⟩,by rw [dword,gg,gf,ge]; exact idx,
        by rw [dword,gg,gf,ge]; exact limit⟩
    obtain ⟨u,pu,mu⟩ := childLoop scan children full h.bound
    exact ⟨u,pu,mu.trans (hg.mem.trans mf)⟩
  rw [decide_eq_false full] at pf
  obtain ⟨g,hg,gg⟩ := x45b5 pf.site.start (pf.localRead 48 (by decide))
  rw [pf.frame 48,mf] at gg
  have pg := pf.later hg (by rw [gg]; rfl) (by rw [gg]; rfl)
  have empty := children.range.2.mp (by omega)
  rw [empty,List.all_nil]
  have val : Valid s g 0x45b9 bits := ⟨pg,by rw [gg,gf,ge,gd,gc,gb,ga]; exact strings,
    by rw [gg,gf,ge,gd,gc,gb]; rfl,by rw [dword,gg]; exact saved⟩
  exact ⟨g,val,hg.mem.trans mf⟩

end Fields
end JobChannel.HTTPS.Agent.ServiceElf.Decode
