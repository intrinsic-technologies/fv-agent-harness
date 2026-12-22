import Kernel.Proofs.ProcRecoveryLoadRange
import Kernel.Proofs.ProcRecoveryLoadTransfer
import Kernel.Proofs.HighCopyArgs

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure CopyCall (i : Fin 16) (s done d addr count : Addr) (z t : View) : Prop where
  args : HighCopy.Args (s-128) 0x2064be (HighCopy.kva d) addr count.toNat t
  bp : t.regs[5] = s
  proc : t.regs[12] = Transport.proc .pinned i
  progress : t.regs[15] = done
  bytes : t.regs[3] = count
  mem : t.ram = pushed s 0x2064be z.ram

variable {i : Fin 16} {s src info done start addr d count : Addr}
  {x y z t u : View} {w : InitialWorld} {D : Addr → Prop} {r : RoleLoader.Role} {m q : Ram}

theorem Caller.scratchImage (h : Caller i s src info x) (fr : Frame (Load.offLookup s) m q)
    (im : RoleLoader.Image w r m) : RoleLoader.Image w r q := by
  have := h.low
  refine im.frame (fr.mono ?_)
  intro p hp bad
  have inside := RoleLoader.region_area r p hp
  unfold RoleLoader.Area at inside
  unfold Window at bad
  omega

theorem moduleLimit (im : RoleLoader.Image w r m)
    (fit : start.toNat+count.toNat ≤ (r.bytes w).size) :
    (r.source+start).toNat + count.toNat ≤ 0xe80000 := by
  have := r.bounds.2.2.2
  have := im.elf.2.1
  rw [BitVec.toNat_add_of_lt (by omega)]
  omega

theorem copyCall (h : Caller i s src info x) (a : Fragment i s done d start count 0x20648d y z)
    (source : memLoad y.ram (s-56) 64 = src) (im : Source.Module w r src y.ram)
    (fit : start.toNat+count.toNat ≤ (r.bytes w).size) :
    Cert 12 z (CopyCall i s done d (r.source+start) count z) := by
  have spill : s+0xffffffffffffffc8#64 = s-56 := by bv_omega
  have saved : memLoad z.ram (s-56#64) 64 = src :=
    (a.frame.load (n := 64) (h.offLookup 56 (by decide))).trans source
  have desc : Inside (Window src.toNat 24) src 24 :=
    ⟨h.srcRange.1,h.srcRange.2.1,fun _ l u => ⟨l,u⟩⟩
  have pa : memLoad z.ram (src + 8#64) 64 = r.source :=
    ((h.srcFrame a.frame).load (n := 64) (desc.sub 8 8 (by decide))).trans im.pa
  have low := moduleLimit im.image fit
  have choose : (r.source+start) >>> 32 = 0 := Form.high_zero _ (by omega)
  have ret := a.toBase.returnSlot
  have sp : s-128#64+8#64 = s-120 := by bv_omega
  apply Cert.atPc a.ip
  read_step ip20648d with [a.bp,spill,saved]
  · exact h.stackInput 56 (by decide)
  reg_step ip206491 with [Form.addLoad64,a.offset,pa,BitVec.add_comm start r.source]
  · exact h.srcRange.sub 8 8 (by decide)
  direct_step ip206495
  reg_step ip206498 with [choose]
  reg_step ip20649c with [choose]
  reg_step ip2064a6 with [choose]
  reg_step ip2064a9 with [choose]
  reg_step ip2064ac with [choose]
  direct_step ip2064b0
  direct_step ip2064b3
  direct_step ip2064b6
  direct_call ip2064b9 to 0x206e60 return 0x2064be
  · rw [ret]; exact h.stackArea 120 8 (by decide) (by decide)
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,h.stackArea 128 16 (by decide) (by decide),by decide,?_⟩,
    ?_,?_,?_,?_,?_⟩
  · simp [ret,sp]
  · simpa using a.ptr
  · simp <;> rfl
  · simpa [bump] using a.bytes
  · simp [sp,ret,word64_at]
  · simpa using a.bp
  · simpa using a.proc
  · simpa using a.progress
  · simpa using a.bytes
  · simp [ret,pushed]

theorem CopyCall.caller (c : CopyCall i s done d (r.source+start) count z t)
    (im : RoleLoader.Image w r t.ram) (fit : start.toNat+count.toNat ≤ (r.bytes w).size)
    (dst : Destination i d count.toNat) (back : UserRun.SlotBacked t.ram i) :
    HighCopy.Caller (s-128) 0x2064be (HighCopy.kva d) d (r.source+start)
      (r.source+start) count.toNat t := by
  have cap : r.source.toNat+(r.bytes w).size ≤ 0xe80000 := by
    have := r.bounds.2.2.2
    have := im.elf.2.1
    omega
  have args : HighCopy.Args (s-128) 0x2064be (HighCopy.kva d)
      (r.source+bump start.toNat) count.toNat t := by simpa [bump] using c.args
  simpa only [bump,BitVec.ofNat_toNat,BitVec.setWidth_eq] using
    args.module_slot im.contents r.bounds.2.2.1 cap fit dst.lo dst.bound back

theorem copyReturn (c : CopyCall i s done d addr count z t)
    (post : HighCopy.Post (s-128) 0x2064be (HighCopy.kva d) d addr count.toNat t u) :
    Cert 5 u (fun v => CopyHead i s (done+count) v ∧ v.ram = u.ram) := by
  have sp : u.regs[4] = s-112 := by rw [post.sp]; bv_omega
  apply Cert.atPc post.pc
  direct_jump ip2064be to 0x206399
  apply stepBack
  exact ⟨⟨⟨sp,(post.regs 5 (by decide) (by decide)).trans c.bp,
    (post.regs 12 (by decide) (by decide)).trans c.proc⟩,
    (post.regs 15 (by decide) (by decide)).trans c.progress⟩,rfl,
    (post.regs 3 (by decide) (by decide)).trans c.bytes⟩

theorem moduleBytes (im : RoleLoader.Image w r m)
    (fit : start.toNat+count.toNat ≤ (r.bytes w).size)
    (copied : PrepCopy.Copied m q d (r.source+start) count.toNat) :
    FileBytes q d (r.bytes w) start.toNat count.toNat := by
  have b : FileBytes m (r.source+start) (r.bytes w) start.toNat count.toNat := by
    simpa only [Nat.zero_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] using
      (FileBytes.source im.contents).sub _ _ fit
  apply b.copy
  intro k hk
  have v := copied k hk
  unfold bump at v
  rw [show peek m (r.source+start+BitVec.ofNat 64 k) =
    some (Kernel.Spec.Elf.baByte (r.bytes w) (start.toNat+k)) from b k hk] at v ⊢
  exact v

def memcpyCost (count : Addr) := 12 + (HighCopy.cost count.toNat + 5)

theorem copyModule (hw : valid w) (h : Caller i s src info x)
    (a : Fragment i s done d start count 0x20648d y z)
    (source : memLoad y.ram (s-56) 64 = src) (im : Source.Module w r src y.ram)
    (fit : start.toNat+count.toNat ≤ (r.bytes w).size)
    (dst : Destination i d count.toNat) (back : UserRun.SlotBacked y.ram i) :
    HighCert.PublicTrack w D (journal i) (memcpyCost count) z
      (fun v => Progress i s (done+count) y v ∧ FileBytes v.ram d (r.bytes w)
        start.toNat count.toNat) := by
  unfold memcpyCost
  refine (HighCert.PublicTrack.ofDirect (copyCall h a source im fit)).bind fun t c => ?_
  have frame : Frame (offLookup s) y.ram t.ram := by
    rw [c.mem]
    exact a.frame.trans (h.scratchFrame _ _)
  have image := h.scratchImage frame im.image
  have call := c.caller image fit dst (h.scratchBack frame back)
  have lim := moduleLimit image fit
  refine (HighCert.PublicTrack.memcpy (D := D) (J := journal i) call
    (.low hw (by omega)) (dst.offKey hw) (HighCopy.module_stable lim)
    (HighCopy.high_stable dst.high) (fun k hk v _ => dst.log k hk v)).bind fun u post => ?_
  refine HighCert.PublicTrack.ofDirect ((copyReturn c post).weaken ?_)
  rintro v ⟨head,mem⟩
  refine ⟨⟨head,?_⟩,?_⟩
  · rw [mem]
    exact transfer h dst a.frame c.mem post.frame post.keep back
  · rw [mem]
    exact moduleBytes image fit post.copied

end Kernel.Proofs.Direct.ProcRecovery.Load
