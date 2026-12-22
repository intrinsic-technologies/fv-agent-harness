"""Generate the service policy from a route and public trust anchors."""
import argparse
import hashlib
import ipaddress
import json
from pathlib import Path
import re
import ssl
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from agent.controller.gen import c_string, provider_suffix, request_policy

DIRECT_HOST = "api.openai.com"
RELAY_HOST = "relay.internal"
RELAY_PORT = 8787
PRIVATE = tuple(map(ipaddress.IPv4Network, ("10.0.0.0/8", "172.16.0.0/12", "192.168.0.0/16")))


def public_policy(model, effort):
    # Both controllers use the same instructions and tool schema. Only the
    # controller embeds the task, which history.c reads as a quoted string.
    head, suffix, _, _ = request_policy(model, effort)
    return (f'#define SERVICE_MODEL "{model}"\n' +
            c_string("initial_head", head) +
            c_string("controller_end", suffix) + c_string("provider_end", provider_suffix(suffix)))


def client_header(host, net):
    _, hop, local, dest, port = net
    # The guest MAC comes from slot 0's startup page.
    peer = ",".join(map(str, hop))
    network = "{{0},{" + peer + "}," + f"{local}u,{dest}u,{port}" + "}"
    # The relay uses a bare Host even though its TCP listener uses port 8787.
    return (f'#define PROVIDER_HOST "{host}"\n#define PROVIDER_AUTHORITY "{host}"\n'
            f'#define PROVIDER_NETWORK {network}\n')


def emit(folder, host, net, roots, model, effort="low"):
    if not re.fullmatch(r"[a-zA-Z0-9_.-]{1,100}", model) or not roots:
        raise ValueError("model or trust policy")
    (folder / "client_profile.h").write_text(client_header(host, net))
    # LLD sorts merged strings by content. Keep its input hostname fixed
    # so references in .text stay in place. measure.py binds both names.
    if host == RELAY_HOST:
        link = folder / "link"
        link.mkdir(exist_ok=True)
        (link / "client_profile.h").write_text(client_header(DIRECT_HOST, net))
    certs = "".join(c_string(f"root_{i}", data) for i, data in enumerate(roots))
    anchors = ",\n".join(f"    {{root_{i}, sizeof(root_{i}) - 1}}" for i in range(len(roots)))
    (folder / "trust.h").write_text(
        certs + "static const struct { const uint8_t *data; size_t size; } anchors[] = {\n"
        + anchors + "\n};\n")
    (folder / "policy.h").write_text(public_policy(model, effort))


# Service trust policy. DER pins correspond to the two public roots
# in https://pki.goog/repository/. A change requires rebuilding this service.
ROOTS = {
    "GTS_Root_R1.pem": "d947432abde7b7fa90fc2e6b59101b1280e0e1c7e4e40fa3c6887fff57a7f4cf",
    "GTS_Root_R4.pem": "349dfa4058c5e263123b398ae795573c4e1313c83fe68f93556cd5e8031b3c7d",
}


def relay_issuer(path):
    data = path.read_bytes()
    if len(data) != 525:
        raise ValueError("expected a 525-byte DER relay issuer")
    trust = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
    try:
        trust.load_verify_locations(cadata=data)
    except ssl.SSLError:
        raise ValueError("invalid DER relay issuer") from None
    # Require a single CA and reject trailing bytes, including another cert.
    if trust.get_ca_certs(binary_form=True) != [data]:
        raise ValueError("expected a single DER CA certificate")
    return data


def anchors(folder, relay_issuer_der=None):
    result = []
    for name, digest in ROOTS.items():
        if relay_issuer_der is not None and name == "GTS_Root_R4.pem":
            result.append(relay_issuer(relay_issuer_der))
            continue
        der = ssl.PEM_cert_to_DER_cert((folder / name).read_text(encoding="ascii"))
        if hashlib.sha256(der).hexdigest() != digest:
            raise ValueError("unexpected trust anchor")
        result.append(der)
    return result


def mac(value):
    if not re.fullmatch(r"(?:[0-9a-fA-F]{2}:){5}[0-9a-fA-F]{2}", value):
        raise ValueError("expected six MAC octets")
    data = bytes.fromhex(value.replace(":", ""))
    if not any(data) or data[0] & 1:
        raise ValueError("expected unicast MAC")
    return data


def network(path, relay=False):
    def unique(pairs):
        result = dict(pairs)
        if len(result) != len(pairs):
            raise ValueError("duplicate network field")
        return result

    cfg = json.loads(path.read_bytes(), object_pairs_hook=unique)
    # A profile may also contain a guest_mac field. Never put
    # its value into the client. Only the MAC on the initial page is used.
    fields = {"guest_ip", "router_mac", "provider_ip", "provider_port"}
    fields.add("host" if relay else "profile")
    optional = set() if relay else {"guest_mac"}
    if not isinstance(cfg, dict) or set(cfg) - optional != fields:
        raise ValueError("unexpected network profile fields")
    for field in set(cfg) - {"provider_port"}:
        if not isinstance(cfg[field], str):
            raise ValueError("network field type")
    hop = mac(cfg["router_mac"])
    if "guest_mac" in cfg and mac(cfg["guest_mac"]) == hop:
        raise ValueError("guest and next hop coincide")
    try:
        local = ipaddress.IPv4Address(cfg["guest_ip"])
        dest = ipaddress.IPv4Address(cfg["provider_ip"])
    except ipaddress.AddressValueError:
        raise ValueError("expected IPv4 addresses") from None
    port = cfg["provider_port"]
    if relay:
        if cfg["host"] != RELAY_HOST or type(port) is not int or port != RELAY_PORT:
            raise ValueError("expected relay.internal on TCP 8787")
        if local == dest or not any(local in net and dest in net for net in PRIVATE):
            raise ValueError("expected distinct addresses in the same RFC 1918 range")
        return None, hop, int(local), int(dest), port
    if not any(local in net for net in PRIVATE):
        raise ValueError("expected private guest address")
    if type(port) is not int or port != 443:
        raise ValueError("expected HTTPS")
    if cfg["profile"] == "synthetic":
        if dest not in ipaddress.IPv4Network("203.0.113.0/24"):
            raise ValueError("expected TEST-NET-3")
    elif cfg["profile"] != "reserved" or not dest.is_global or dest.is_multicast:
        raise ValueError("expected reviewed public unicast profile")
    return None, hop, int(local), int(dest), port


def inputs():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("out", type=Path)
    parser.add_argument("--network", type=Path, required=True)
    parser.add_argument("--certs", type=Path, default=Path("/etc/ssl/certs"))
    parser.add_argument("--relay-issuer-der", type=Path,
                        help="select relay.internal on TCP 8787 with this 525-byte DER CA certificate")
    args = parser.parse_args()
    relay = args.relay_issuer_der is not None
    try:
        net = network(args.network, relay)
        roots = anchors(args.certs, args.relay_issuer_der)
    except (OSError, UnicodeError, json.JSONDecodeError):
        parser.error("cannot read service profile or trust anchors")
    except ValueError as exc:
        parser.error(str(exc))
    return args.out, RELAY_HOST if relay else DIRECT_HOST, net, roots


if __name__ == "__main__":
    emit(*inputs(), "gpt-6.2-sol")
