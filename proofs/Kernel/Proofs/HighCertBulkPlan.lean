import Kernel.Proofs.HighCertPublicCopy
import Kernel.Proofs.ResumeRoundTrip
import Kernel.Proofs.UserCopyRunComplete
import Kernel.Proofs.UserCopyRunSlotTransfer

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Direct.UserCopy.Bulk (Buffers user vaOf scratch dest journal)
open Direct.HighCert (OffKey)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {m : Ram} {x y : View} {b c : PlatformState} {u : Fin 16} {wr : Bool}
variable {va q len s ret : Addr} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {I : Resume.Post}

structure BulkActual (w : InitialWorld) (wr : Bool) (u : Fin 16) (va q len s ret : Addr)
    (x : View) (c : PlatformState) : Prop where
  pc : c.cpu.RIP = ret
  sp : c.cpu.GPR[4] = s+80#64
  result : c.cpu.GPR[0] = Direct.UserCopy.Access.result x.ram wr u va len
  bx : c.cpu.GPR[3] = x.regs[3]
  bp : c.cpu.GPR[5] = x.regs[5]
  r12 : c.cpu.GPR[12] = x.regs[12]
  r13 : c.cpu.GPR[13] = x.regs[13]
  r14 : c.cpu.GPR[14] = x.regs[14]
  r15 : c.cpu.GPR[15] = x.regs[15]
  bytes : c.cpu.GPR[0] = 0 → Direct.UserCopy.Bulk.Bytes wr x.ram c.cpu.external u va q len.toNat
  frame : Frame (fun p => Resume.StableByte w p ∧ ¬ scratch s p ∧ ¬ dest wr u q len.toNat p)
    x.ram c.cpu.external
  unchanged : len = 0 ∨ c.cpu.GPR[0] ≠ 0 →
    Frame (fun p => Resume.StableByte w p ∧ ¬ scratch s p) x.ram c.cpu.external
  pages : Frame (SlotInit.pages u) x.ram c.cpu.external
  layout : Direct.UserMap.LayoutWords c.cpu.external
  fetch : memLoad c.cpu.external (s+72) 64 = ret
  slotFrame : wr = false → Frame (c6iMetalLayout.slotRange u).contains x.ram c.cpu.external

private theorem dest_match {j : Nat} {p : Addr}
    (hit : j < len.toNat) (map : userByteAddress x.ram u (va.toNat+j) true p)
    (buf : Buffers Writable D wr u (user (!wr) x) q len s x.ram) :
    Support D (vaOf wr p (q+bump j)) := by
  cases wr
  · exact buf.kernel.support (fun _ => Writable.readable) buf.stable j hit
  · have slot := userByteAddress_in_slot map
    exact .inr ⟨Direct.UserCopy.Bulk.slot_high slot,
      Nat.lt_of_lt_of_le slot.2 (c6iMetalLayout_slotBounds u).2.1⟩

private theorem actualBytes
    (post : Direct.UserCopy.Bulk.Result wr u va q len s ret x y)
    (rel : Matches D y (view c))
    (buffers : len ≠ 0 → Direct.UserCopy.Access.result x.ram wr u va len = 0 →
      Buffers Writable D wr u (user (!wr) x) q len s x.ram)
    (ok : c.cpu.GPR[0] = 0) : Direct.UserCopy.Bulk.Bytes wr x.ram c.cpu.external u va q len.toNat := by
  have eq : c.cpu.GPR = y.regs := rel.regs
  rw [eq] at ok
  intro j hj
  have ne : len ≠ 0 := by intro h; simp [h] at hj
  obtain ⟨p,map,get⟩ := post.bytes ok j hj
  have hit := dest_match hj map (buffers ne (post.result.symm.trans ok))
  exact ⟨p,map,(rel.mem _ hit).trans get⟩

private theorem copyTables
    (req : UserCopy.Bulk.Request m wr u va len s ret x)
    (post : Direct.UserCopy.Bulk.Result wr u va q len s ret x y)
    (buffers : len ≠ 0 → Direct.UserCopy.Access.result x.ram wr u va len = 0 →
      Buffers Writable D wr u (user (!wr) x) q len s x.ram) :
    Frame (SlotInit.pages u) x.ram y.ram ∧ Frame Direct.UserMap.layoutArea x.ram y.ram := by
  by_cases bad : len = 0 ∨ y.regs[0] ≠ 0
  · have fr := post.unchanged bad
    have := req.space.hi
    have := req.space.lo
    have := req.space.sub
    constructor
    · apply fr.mono
      intro p hp
      have := (BootPT.slot_bounds u).1
      unfold SlotInit.pages Window at hp
      unfold scratch Window
      omega
    · apply fr.mono
      intro p hp
      unfold Direct.UserMap.layoutArea Window at hp
      unfold scratch Window
      omega
  have ok : y.regs[0] = 0 := Classical.byContradiction fun h => bad (.inr h)
  have buf := buffers (fun h => bad (.inl h)) (post.result.symm.trans ok)
  exact ⟨post.frame.mono (req.space.pages buf),post.frame.mono (req.space.layout buf)⟩

private theorem retained
    (req : UserCopy.Bulk.Request m wr u va len s ret x)
    (post : Direct.UserCopy.Bulk.Result wr u va q len s ret x y)
    (rel : Matches D y (view c))
    (buffers : len ≠ 0 → Direct.UserCopy.Access.result x.ram wr u va len = 0 →
      Buffers Writable D wr u (user (!wr) x) q len s x.ram) :
    memLoad c.cpu.external (s+72) 64 = ret ∧
    (wr = false → Frame (c6iMetalLayout.slotRange u).contains x.ram c.cpu.external) := by
  have keep : Frame (fun a => (s.toNat+72 ≤ a.toNat ∧ a.toNat < s.toNat+80) ∨
      (wr = false ∧ (c6iMetalLayout.slotRange u).contains a)) x.ram y.ram := by
    intro a ha
    have sub := req.space.sub
    have hi := req.space.hi
    have away : ¬ scratch s a := by
      unfold scratch Window
      rcases ha with h | ⟨_,hit⟩
      · omega
      · have := Direct.UserCopy.Bulk.slot_high hit
        omega
    by_cases bad : len = 0 ∨ y.regs[0] ≠ 0
    · exact post.unchanged bad _ away
    have ok : y.regs[0] = 0 := Classical.byContradiction fun h => bad (.inr h)
    have buf := buffers (fun h => bad (.inl h)) (post.result.symm.trans ok)
    apply post.frame a
    refine ⟨away,?_⟩
    rcases ha with h | ⟨rfl,hit⟩
    · exact (req.space.locals (a := a) buf (by unfold Window; omega)).2
    · exact buf.slotOff hit
  constructor
  · have stack : Inside Workspace (s+72) 8 := req.stack.sub 72 8 (by decide)
    have bound : (s+72).toNat = s.toNat + 72 := addr_sum s 72 (by have := req.hi; omega)
    have first : memLoad c.cpu.external (s+72) 64 = memLoad y.ram (s+72) 64 :=
      rel.mem.load (stack.mono fun _ h => Direct.HighCert.Support.inputs D h.input)
    rw [first,← req.fetch]
    apply keep.load
    exact ⟨stack.1,stack.2.1,fun p hp hq => .inl (by omega)⟩
  · intro rd a hit
    have support : Support D a := .inr ⟨Direct.UserCopy.Bulk.slot_high hit,
      Nat.lt_of_lt_of_le hit.2 (c6iMetalLayout_slotBounds u).2.1⟩
    exact (rel.mem a support).trans (keep a (.inr ⟨rd,hit⟩))

theorem BulkActual.of_result (req : UserCopy.Bulk.Request m wr u va len s ret x)
    (post : Direct.UserCopy.Bulk.Result wr u va q len s ret x y)
    (rel : Matches D y (view c)) (fr : Frame (Resume.StableByte w) y.ram c.cpu.external)
    (buffers : len ≠ 0 → Direct.UserCopy.Access.result m wr u va len = 0 →
      Buffers Writable D wr u (user (!wr) x) q len s x.ram) :
    BulkActual w wr u va q len s ret x c := by
  have eq : c.cpu.GPR = y.regs := rel.regs
  have same := Direct.UserCopy.Access.result_frame req.frame wr va len
  rw [← same] at buffers
  obtain ⟨pages,layout⟩ := copyTables req post buffers
  obtain ⟨fetch,slots⟩ := retained req post rel buffers
  refine ⟨rel.pc.trans post.pc,by rw [eq]; exact post.sp,by rw [eq]; exact post.result,
    by rw [eq]; exact post.bx,by rw [eq]; exact post.bp,by rw [eq]; exact post.r12,
    by rw [eq]; exact post.r13,by rw [eq]; exact post.r14,by rw [eq]; exact post.r15,
    actualBytes post rel buffers,(post.frame.mono fun _ h => h.2).trans (fr.mono fun _ h => h.1),
    ?_,pages.trans (rel.mem.mono ?_),req.data.frame (layout.trans (rel.mem.mono ?_)),fetch,slots⟩
  · intro bad
    rw [eq] at bad
    exact ((post.unchanged bad).mono fun _ h => h.2).trans (fr.mono fun _ h => h.1)
  · intro p hp
    apply Direct.HighCert.Support.inputs
    have tables := UserState.pages_area u p hp
    grind only [Direct.Inputs]
  · intro p hp
    apply Direct.HighCert.Support.inputs
    have data : inData p := by
      unfold Direct.UserMap.layoutArea Window at hp
      unfold inData
      omega
    grind only [Direct.Inputs]

theorem address_pages {r : Ram} {a : Nat} {p : Addr} (tree : UserState.Tree m u)
    (hf : Frame (SlotInit.pages u) m r) :
    userByteAddress r u a wr p ↔ userByteAddress m u a wr p := by
  have entry : ∀ t, t < 67 → ∀ j, SlotMap.entry r u t j = SlotMap.entry m u t j :=
    fun t ht j => hf.read_word8 _ (SlotInit.cell_inside u ht j).byte
  have walk : ∀ i j k l, walkUserIndices r (c6iMetalLayout.slotPml4 u) i j k l =
      walkUserIndices m (c6iMetalLayout.slotPml4 u) i j k l := by
    intro i j k l
    rw [(tree.frame hf).holds.walk,tree.holds.walk]
    unfold SlotMap.lookup
    split
    · rw [entry _ (show 3 + k.val < 67 by omega)]
    · split
      · rw [entry _ (show 35 + (j.val-8) < 67 by omega)]
      · rfl
  have vaEq : walkUserVa r (c6iMetalLayout.slotPml4 u) a =
      walkUserVa m (c6iMetalLayout.slotPml4 u) a := walk _ _ _ _
  unfold userByteAddress
  rw [vaEq]

end Kernel.Proofs.Direct.SlotModel.HighCert
