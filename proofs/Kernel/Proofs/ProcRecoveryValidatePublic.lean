import Kernel.Proofs.ProcRecoveryPublicCopy

namespace Kernel.Proofs.Direct.ProcRecovery
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader Kernel.Spec.World Kernel.Spec.Elf
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {s ret src info : Addr} {x : View} {r : RoleLoader.Role}

namespace Table

theorem bootPublic (hw : valid w) (h : Stack s x) (desc : Descriptor s src)
    (pc : x.pc = 0x205ff6) (arg : x.regs[15] = src)
    (d : Source.Module w r src x.ram) (head : HeaderBytes x.ram (r.bytes w))
    (present : Present x.ram) :
    HighCert.PublicTrack w D J (steps x.ram) x (fun t => Post s x t ∧
      HeaderBytes t.ram (r.bytes w) ∧ TableBytes t.ram (r.bytes w)) := by
  have count : (Count.value x.ram).toNat = elfPhCount (r.bytes w) := head.count
  have valid := d.image.elf
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,lo,hi,_⟩ := valid
  have lower : 1 ≤ (Count.value x.ram).toNat := count.symm ▸ lo
  have upper : (Count.value x.ram).toNat ≤ 16 := count.symm ▸ hi
  have beginning := directPresent (start h desc pc arg lower upper) present
  unfold steps
  refine (HighCert.PublicTrack.ofDirect beginning).bind ?_
  rintro y ⟨q,p⟩
  have len : length x.ram = 56 * elfPhCount (r.bytes w) := by rw [length,count]
  have read := Source.bootPublic (D := D) (J := J) hw q.caller (q.source d) p head.offset len
  refine read.bind ?_
  rintro z ⟨c,bytes⟩
  have stack : Stack s z := ⟨c.sp,h.low,h.high⟩
  refine (HighCert.PublicTrack.ofDirect (afterRead stack c.pc c.ax)).weaken fun t last => ?_
  have post := finishRead h q c last
  exact ⟨post,post.header h head,table_after h last.frame hi bytes⟩

end Table

namespace Header

theorem bootPublic (hw : valid w) (h : Table.Stack s x) (desc : Table.Descriptor s src)
    (ip : x.pc = 0x205f7e) (arg : x.regs[15] = src)
    (d : Source.Module w r src x.ram) (head : HeaderBytes x.ram (r.bytes w))
    (present : Present x.ram) :
    HighCert.PublicTrack w D J (18 + Table.steps x.ram) x (fun t => Table.Post s x t ∧
      HeaderBytes t.ram (r.bytes w) ∧ TableBytes t.ram (r.bytes w)) := by
  refine (HighCert.PublicTrack.ofDirect (accepted ip (head.magic d.image.elf))).bind ?_
  rintro y ⟨pc,regs,mem⟩
  have stack : Table.Stack s y := ⟨by rw [regs]; exact h.sp,h.low,h.high⟩
  have read := Table.bootPublic (D := D) (J := J) hw stack desc pc (by rw [regs]; exact arg)
    (show Source.Module w r src y.ram from mem.symm ▸ d) (mem.symm ▸ head) (mem.symm ▸ present)
  rw [mem] at read
  refine read.weaken ?_
  rintro t ⟨q,hdr,tbl⟩
  refine ⟨⟨q.pc,q.sp,q.ax,q.count,?_,?_⟩,hdr,tbl⟩
  · rw [← regs]; exact q.regs
  · rw [← mem]; exact q.frame

end Header

namespace Validate

theorem stagePublic (hw : valid w) (h : Caller s ret src info x) (d : Source.Module w r src x.ram)
    (p : Present x.ram) :
    HighCert.PublicTrack w D J (stageCost (r.bytes w)) x (fun z =>
      Ready s src info x z ∧ HeaderBytes z.ram (r.bytes w) ∧ TableBytes z.ram (r.bytes w)) := by
  unfold stageCost
  refine (publicPresent (copyHeaderPublic (D := D) (J := J) hw h d p) p).bind ?_
  rintro y ⟨⟨a,hdr⟩,pp⟩
  have st : Table.Stack s y := ⟨a.sp,h.low,h.high⟩
  have next := Header.bootPublic (D := D) (J := J) hw st h.descriptor a.pc a.r15 (h.moduleAfter a.frame d) hdr pp
  have count : (Count.value y.ram).toNat = elfPhCount (r.bytes w) := hdr.count
  rw [Table.steps,Table.length,count] at next
  refine next.weaken ?_
  rintro z ⟨b,head,table⟩
  exact ⟨a.ready b (head.magic d.image.elf),head,table⟩

theorem bootPublic (hw : valid w) (h : Caller s ret src info x) (d : Source.Module w r src x.ram) (p : Present x.ram) :
    HighCert.PublicTrack w D J (cost (r.bytes w)) x (BootPost w r s ret src info x) := by
  unfold cost
  refine (stagePublic (D := D) (J := J) hw h d p).bind ?_
  rintro y ⟨start,hdr,tbl⟩
  exact HighCert.PublicTrack.ofDirect (finish h d start hdr tbl)

end Validate
end Kernel.Proofs.Direct.ProcRecovery
