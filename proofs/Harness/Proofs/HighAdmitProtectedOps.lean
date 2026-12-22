import Harness.Proofs.ProcessHighDeliverOps
import Harness.Proofs.ProcessScrubWalk
import Harness.Proofs.LibTablesGeneric
import Harness.Proofs.ServiceHistoryCompare

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ServiceElf.Transport (ProtectedWalk ProtectedWrite ProtectedTarget CertCursor SafeEdge SiteAt certRecord)

abbrev PrivatePC (pc : Word) : Prop :=
  pc ≠ pcAt 0x49b8 ∧ pc ≠ pcAt 0x1a82 ∧ pc ≠ pcAt 0x18cc

variable {σ : Type} [PhysicalMemory σ] {s t origin : X86.State σ}
  {x : Word} {n i j : Nat} {c : Region}

theorem PrivatePC.target (h : PrivatePC x) (rip : t.RIP = x) : ProtectedTarget t :=
  ⟨fun e => h.1 (rip.symm.trans e),fun e => h.2.1 (rip.symm.trans e),
    fun e => (h.2.2 (rip.symm.trans e)).elim⟩

theorem privateStill (eq : t.external = s.external) : ProtectedWrite s t :=
  ⟨fun _ _ => by rw [eq],.still eq⟩

variable [Bindings] [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]

structure PrivateCursor (c : Region) (origin s : X86.State σ) (i : Nat) : Prop
    extends CertCursor c origin s i where
  secure : ProtectedWalk origin s

theorem PrivateCursor.start (h : Binary.Site c s i) : PrivateCursor c s s i :=
  ⟨CertCursor.start h,.nil _⟩

theorem privateExec {bs : Bytes} {op : X86.State σ → X86Proofs.Effect} {pre : X86.State σ → Prop}
    (h : PrivateCursor c origin s i) (j : Nat)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (exactly : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (mem : (applyWrites s (op s).writes).external = s.external)
    (dest : (op s).rip = pcAt j)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (lo : i < 0x4c6e := by decide)
    (safe : SafeEdge i (pcAt j) := by first | decide | split <;> decide)
    (pin : Slice image i bs := by exact sectionAt (by decide +kernel))
    (site : SiteAt i bs.length s pre := by transport_site)
    (away : PrivatePC (pcAt j) := by first | decide | split <;> decide) :
    ∃ t, PrivateCursor c origin t j ∧ (op s).Holds s t := by
  have code := h.toSite.part _ base bytes
  obtain ⟨t,step,r,e⟩ := run s h.ready code ok
  have eq := (exactly s h.ready code ok t step).trans mem
  have edge := certRecord h.toSite run exactly ok base bytes step
    (by rw [e.rip,dest]; exact safe) lo pin site
  have path := h.secure.join (.one edge (privateStill eq) (away.target (e.rip.trans dest)))
  have p : Binary.Cursor c origin t j :=
    ⟨⟨r,e.rip.trans dest,h.wide,CodeIn.of_external_eq eq h.text⟩,
      h.route.join (.cons (by rw [Member,h.rip]; exact range) step (.nil _)),eq.trans h.mem⟩
  exact ⟨t,⟨⟨p,path.walk⟩,path⟩,e⟩

variable [DataModel σ]

theorem privateStack {lo hi : Nat} (ch : Binary.Change s t lo hi)
    (above : Launch.Machine.srcEnd ≤ lo) : ProtectedWrite s t :=
  ⟨Code.preserve ch (.inr (Nat.le_trans (by decide) above)) (.inr above),
    .above ch (Nat.le_trans (by decide) above)⟩

variable [Separate σ]

theorem CertPush.secure (w : CertPush s t i x) (room : Space s n)
    (bound : 8 ≤ n := by decide) (away : PrivatePC (pcAt i) := by decide) :
    ProtectedWalk s t := by
  have pos := room.push bound
  unfold Space at room
  have ch := Binary.store (s := s) (t := t) (x := pushAddr s) (v := x) w.mem
    (by change (pushAddr s).toNat + 8 ≤ 2^64; omega)
  exact .one w.cert (privateStack ch (by change 0x103ef1000 ≤ _; omega)) (away.target w.rip)

theorem CertPut.secure {v : BitVec n} (w : CertPut s t i x v) (ok : Writable x (n/8))
    (away : PrivatePC (pcAt i) := by decide) : ProtectedWalk s t := by
  have ch := w.toPutBlock.change
  unfold Writable at ok
  refine .one w.cert ⟨Code.preserve ch ?_ ?_,.above ch (by omega)⟩ (away.target w.rip)
  · change x.toNat + n/8 ≤ 0x100de79a4 ∨ 0x100de7db0 ≤ x.toNat
    omega
  · change x.toNat + n/8 ≤ 0x103ef0000 ∨ 0x103ef1000 ≤ x.toNat
    omega

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
